module

public import NHBandPoisson.CrossoverSourceGaussianArcLimit
public import NHBandPoisson.CrossoverSourceConjugationInProbability

/-! Under the filtered Gaussian ring reference, tight random
conjugators preserve the centered adjacent-increment law of large
numbers. -/

@[expose] public noncomputable section

open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "P" => F × F
local notation "M" => Matrix F F ℂ

section Entrywise

open scoped Matrix.Norms.Elementwise

private def sourceEntrywiseNorm (A : M) : ℝ := ‖A‖

private theorem exists_sourceL2Norm_le_entrywise :
    ∃ C > 0, ∀ A : M, ‖Matrix.toEuclideanCLM (n := F) (𝕜 := ℂ) A‖ ≤ C * sourceEntrywiseNorm A := by
  let T := (Matrix.toEuclideanCLM (n := F) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
  let C := (∑ i : F, ∑ j : F, ‖T (Matrix.single i j 1)‖) + 1
  refine ⟨C, by unfold C; positivity, fun A ↦ ?_⟩
  have hA : A = ∑ i : F, ∑ j : F, (A i j) • Matrix.single i j 1 := by
    simp_rw [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single A
  have hT : T A = ∑ i : F, ∑ j : F, (A i j) • T (Matrix.single i j 1) := by
    conv_lhs => rw [hA]
    simp only [map_sum, map_smul]
  change ‖T A‖ ≤ C * ‖A‖
  rw [hT]
  calc
    _ ≤ ∑ i : F, ∑ j : F, ‖A i j‖ * ‖T (Matrix.single i j 1)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      simpa only [norm_smul] using (norm_sum_le Finset.univ
        (fun j : F ↦ (A i j) • T (Matrix.single i j 1)))
    _ ≤ ∑ i : F, ∑ j : F, ‖A‖ * ‖T (Matrix.single i j 1)‖ :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (Matrix.norm_entry_le_entrywise_sup_norm A (i := i) (j := j))
          (norm_nonneg _)
    _ ≤ _ := by
      simp_rw [← Finset.mul_sum]
      unfold C
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg A)

end Entrywise

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 4500000 in
theorem tendsto_measureReal_crossoverSource_gaussianConjugated_norm_gt
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hBulk : ∀ j, q j ≤ 1 - δ)
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (r s : Fin 2)
    (H : ∀ j, (Fin (l j + 1) × P → ℝ) → Fin (l j + 1) → M) :
    let L (j : ℕ) := l j + 1
    let w (j : ℕ) := crossoverScalarARWeight (q j) (L j)
    let v (j : ℕ) := crossoverAdjacentCovarianceMatrix (crossoverScalarFilterVariance (L j) (w j))
      (crossoverScalarFilterAdjacentCovariance (L j) (w j))
    let μ (j : ℕ) := Measure.pi (fun _ : Fin (L j) × P ↦ gaussianReal 0 1)
    let G (j : ℕ) (x : Fin (L j) × P → ℝ) (i : Fin (L j)) :=
      crossoverSourceFilteredHermitian (Finset.range (L j)) (w j) x i
    let X (j : ℕ) (x : Fin (L j) × P → ℝ) (i : Fin (L j)) := (L j : ℂ)⁻¹ •
      (G j x (((finRotate (L j)).symm ^ r.val) i) * G j x (((finRotate (L j)).symm ^ s.val) i) -
        ((v j r s : ℂ) * (k : ℂ)) • (1 : M))
    (∀ p > (0 : ℝ), ∃ B ≥ 0, ∀ η > (0 : ℝ), ∃ m : ℕ,
      ∃ (cell : ∀ j, Fin (L j) → Fin m) (A : ∀ j, (Fin (L j) × P → ℝ) → Fin m → M)
        (Bad : ∀ j, Set (Fin (L j) × P → ℝ)),
      ∀ᶠ j in atTop, (μ j).real (Bad j) ≤ p ∧
        ∀ x ∉ Bad j,
          (∀ i, IsUnit (H j x i) ∧ ‖H j x i‖ ≤ B ∧ ‖(H j x i)⁻¹‖ ≤ B) ∧
          (∀ t, IsUnit (A j x t) ∧ ‖A j x t‖ ≤ B ∧ ‖(A j x t)⁻¹‖ ≤ B) ∧
          ∀ i, ‖H j x i - A j x (cell j i)‖ ≤ η) →
    ∀ ε > (0 : ℝ), Tendsto (fun j ↦ (μ j).real
      {x | ε < ‖∑ i, H j x i * X j x i * (H j x i)⁻¹‖}) atTop (𝓝 0) := by
  intro L w v μ G X hFreeze
  let Z (j : ℕ) (x : Fin (L j) × P → ℝ) (i : Fin (L j)) :=
    G j x (((finRotate (L j)).symm ^ r.val) i) * G j x (((finRotate (L j)).symm ^ s.val) i) -
      ((v j r s : ℂ) * (k : ℂ)) • (1 : M)
  let : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ by unfold μ; infer_instance
  obtain ⟨C, hC, hL2⟩ := exists_sourceL2Norm_le_entrywise (k := k)
  have hNorm (A : M) : ‖A‖ ≤ C * sourceEntrywiseNorm A := hL2 A
  have hLen (j : ℕ) : 0 < (L j : ℝ) := by unfold L; positivity
  refine tendsto_measureReal_crossoverSource_conjugated_sum_norm_gt μ L H X ?_ hFreeze ?_
  · intro p hp
    let D (a b : F) := (Fintype.card (P × P) : ℝ) *
      (∑ j : P × P, ‖(crossoverCompactHermitianBasis k j.1 * crossoverCompactHermitianBasis k j.2) a b‖^2) *
      (crossoverCyclicMonomialVarianceBound 2 * (12 / δ^2)^4)
    let K := C * (1 + ∑ a : F, ∑ b : F, D a b)
    have hK : 0 < K := by
      have hD (a b : F) : 0 ≤ D a b := by
        unfold D
        exact mul_nonneg (by positivity) (mul_nonneg (crossoverCyclicMonomialVarianceBound_nonneg _)
          (by positivity))
      have h := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
        Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) ↦ hD a b
      exact mul_pos hC (by linarith)
    refine ⟨K / p, (div_pos hK hp).le, ?_⟩
    filter_upwards [hL.eventually_ge_atTop 1] with j hj
    have hQ (i : Fin (L j)) (a b : F) :
        Integrable (fun x ↦ ‖Z j x i a b‖^2) (μ j) ∧
        (∫ x, ‖Z j x i a b‖^2 ∂μ j) ≤ D a b := by
      have h := integrable_and_integral_norm_sq_crossoverSource_quadratic_subarc (hq j)
        hδ hδ' (hBulk j) hj {i} r s a b
      simpa only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul, Z] using h
    have hI (i : Fin (L j)) : Integrable (fun x ↦ ‖Z j x i‖) (μ j) ∧
        (∫ x, ‖Z j x i‖ ∂μ j) ≤ K := by
      let B (x : Fin (L j) × P → ℝ) := C * (1 + ∑ a : F, ∑ b : F, ‖Z j x i a b‖^2)
      have hB : Integrable B (μ j) :=
        ((integrable_const _).add (integrable_finsetSum _ fun a _ ↦
          integrable_finsetSum _ fun b _ ↦ (hQ i a b).1)).const_mul _
      have hMeas : Continuous (fun x ↦ Z j x i) := by
        exact ((continuous_crossoverSourceFilteredHermitian _ _ _).matrix_mul
          (continuous_crossoverSourceFilteredHermitian _ _ _)).sub continuous_const
      have hLe (x : Fin (L j) × P → ℝ) : ‖Z j x i‖ ≤ B x := by
        have hn := sq_norm_le_ginibreHilbertSchmidtSq (Z j x i)
        change sourceEntrywiseNorm (Z j x i)^2 ≤ ginibreHilbertSchmidtSq (Z j x i) at hn
        rw [ginibreHilbertSchmidtSq_eq_sum] at hn
        have hSimple : sourceEntrywiseNorm (Z j x i) ≤ 1 + ∑ a : F, ∑ b : F, ‖Z j x i a b‖^2 := by
          nlinarith only [hn, sq_nonneg (sourceEntrywiseNorm (Z j x i) - 1 / 2)]
        exact (hNorm _).trans (mul_le_mul_of_nonneg_left hSimple hC.le)
      have hInt : Integrable (fun x ↦ ‖Z j x i‖) (μ j) :=
        hB.mono' hMeas.norm.measurable.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hLe x)
      refine ⟨hInt, (integral_mono hInt hB hLe).trans ?_⟩
      unfold B K
      rw [integral_const_mul, integral_add (integrable_const _)
        (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hQ i a b).1)]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hQ i a b).1)]
      simp_rw [integral_finsetSum _ (fun b _ ↦ (hQ i _ b).1)]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ (hQ i a b).2)) hC.le
    let V (x : Fin (L j) × P → ℝ) := ∑ i, ‖X j x i‖
    have hX (i : Fin (L j)) (x : Fin (L j) × P → ℝ) :
        ‖X j x i‖ = (L j : ℝ)⁻¹ * ‖Z j x i‖ := by
      change ‖(L j : ℂ)⁻¹ • Z j x i‖ = _
      rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hV : Integrable V (μ j) := by
      unfold V
      simp_rw [hX]
      exact integrable_finsetSum _ fun i _ ↦ (hI i).1.const_mul _
    have hEV : (∫ x, V x ∂μ j) ≤ K := by
      unfold V
      simp_rw [hX, ← Finset.mul_sum]
      rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (hI i).1)]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hI i).2)
        (inv_nonneg.mpr (hLen j).le)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (hLen j).ne', one_mul]
    have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ j)
      (ae_of_all _ fun x ↦ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _ : 0 ≤ V x))
      hV (K / p)
    have hTail : (μ j).real {x | K / p ≤ V x} ≤ K / (K / p) := by
      apply (le_div_iff₀ (div_pos hK hp)).mpr
      rw [mul_comm]
      exact hMarkov.trans hEV
    refine (measureReal_mono (show {x | K / p < V x} ⊆ {x | K / p ≤ V x} from
      fun x hx ↦ (show K / p ≤ V x from (show K / p < V x from hx).le))).trans ?_
    exact hTail.trans_eq (by field_simp [hK.ne', hp.ne'])
  · intro S ε hε
    have h := tendsto_measureReal_crossoverSource_gaussianQuadraticArc_norm_gt (k := k) hδ hδ' q hq hBulk
      l hL S r s (ε / C) (div_pos hε hC)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun j ↦ ?_) h
    refine measureReal_mono ?_ (measure_ne_top (μ j) _)
    intro x hx
    have hSum : (∑ i ∈ S j, X j x i) = (L j : ℂ)⁻¹ • ∑ i ∈ S j, Z j x i := by
      rw [Finset.smul_sum]
    have hBound : ‖∑ i ∈ S j, X j x i‖ ≤ C * (sourceEntrywiseNorm (∑ i ∈ S j, Z j x i) / (L j : ℝ)) := by
      rw [hSum, norm_smul, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (hNorm _) (inv_nonneg.mpr (hLen j).le)).trans_eq (by ring)
    change ε / C < sourceEntrywiseNorm (∑ i ∈ S j, Z j x i) / (L j : ℝ)
    exact (div_lt_iff₀ hC).mpr (by rw [mul_comm]; exact (show ε < ‖∑ i ∈ S j, X j x i‖ from hx).trans_le hBound)

end NHBandPoisson
