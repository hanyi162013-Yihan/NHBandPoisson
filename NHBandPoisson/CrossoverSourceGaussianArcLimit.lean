module

public import NHBandPoisson.CrossoverSourceGaussianQuadraticArcs
public import NHBandPoisson.CompactRandomTestConvergence

/-! The centered adjacent-product averages over arbitrary deterministic
arcs vanish in probability under the filtered Gaussian reference law. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => F × F

theorem continuous_crossoverSourceFilteredHermitian {L : ℕ}
    (T : Finset ℕ) (w : ℕ → ℝ) (i : Fin L) :
    Continuous (fun x : Fin L × P → ℝ ↦ crossoverSourceFilteredHermitian T w x i) := by
  apply (crossoverCompactFrobeniusCoordinates k).continuous.comp
  apply continuous_pi
  intro p
  unfold crossoverFilteredCoordinate crossoverFilteredInnovation
  fun_prop

set_option maxHeartbeats 1400000 in
theorem tendsto_measureReal_crossoverSource_gaussianQuadraticArc_norm_gt
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hBulk : ∀ j, q j ≤ 1 - δ)
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (S : ∀ j, Finset (Fin (l j + 1))) (r s : Fin 2) :
    let L (j : ℕ) := l j + 1
    let w (j : ℕ) := crossoverScalarARWeight (q j) (L j)
    let v (j : ℕ) := crossoverAdjacentCovarianceMatrix (crossoverScalarFilterVariance (L j) (w j))
      (crossoverScalarFilterAdjacentCovariance (L j) (w j))
    let μ (j : ℕ) := Measure.pi (fun _ : Fin (L j) × P ↦ gaussianReal 0 1)
    let G (j : ℕ) (x : Fin (L j) × P → ℝ) (i : Fin (L j)) :=
      crossoverSourceFilteredHermitian (Finset.range (L j)) (w j) x i
    let Z (j : ℕ) (x : Fin (L j) × P → ℝ) := ∑ i ∈ S j,
      (G j x (((finRotate (L j)).symm ^ r.val) i) * G j x (((finRotate (L j)).symm ^ s.val) i) -
        ((v j r s : ℂ) * (k : ℂ)) • (1 : M))
    ∀ ε > 0, Tendsto (fun j ↦ (μ j).real {x | ε < ‖Z j x‖ / (L j : ℝ)}) atTop (𝓝 0) := by
  intro L w v μ G Z ε hε
  let C (a b : F) := (Fintype.card (P × P) : ℝ) *
    (∑ j : P × P, ‖(crossoverCompactHermitianBasis k j.1 * crossoverCompactHermitianBasis k j.2) a b‖^2) *
    (crossoverCyclicMonomialVarianceBound 2 * (12 / δ^2)^4)
  let D := ∑ a : F, ∑ b : F, C a b
  have hD : 0 ≤ D := by
    unfold D C
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (mul_nonneg (crossoverCyclicMonomialVarianceBound_nonneg _)
        (by positivity))
  let X (j : ℕ) (x : Fin (L j) × P → ℝ) := ‖Z j x‖ / (L j : ℝ)
  let : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ by unfold μ; infer_instance
  have hMoment : ∀ᶠ j in atTop, Integrable (fun x ↦ (X j x)^2) (μ j) ∧
      (∫ x, (X j x)^2 ∂μ j) ≤ D / (L j : ℝ) := by
    filter_upwards [hL.eventually_ge_atTop 1] with j hj
    have hQ (a b : F) : Integrable (fun x ↦ ‖Z j x a b‖^2) (μ j) ∧
        (∫ x, ‖Z j x a b‖^2 ∂μ j) ≤ ((S j).card : ℝ) * C a b := by
      have h := integrable_and_integral_norm_sq_crossoverSource_quadratic_subarc (hq j)
        hδ hδ' (hBulk j) hj (S j) r s a b
      simpa only [Z, Matrix.sum_apply] using h
    let H (x : Fin (L j) × P → ℝ) := ∑ a : F, ∑ b : F, ‖Z j x a b‖^2
    have hH : Integrable H (μ j) := integrable_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ (hQ a b).1
    have hMeas : Continuous (Z j) := by
      unfold Z
      apply continuous_finsetSum
      intro i _
      exact ((continuous_crossoverSourceFilteredHermitian _ _ _).matrix_mul
        (continuous_crossoverSourceFilteredHermitian _ _ _)).sub continuous_const
    have hPoint (x : Fin (L j) × P → ℝ) : ‖Z j x‖^2 ≤ H x := by
      simpa only [H, ginibreHilbertSchmidtSq_eq_sum] using sq_norm_le_ginibreHilbertSchmidtSq (Z j x)
    have hI : Integrable (fun x ↦ ‖Z j x‖^2) (μ j) := hH.mono'
      (hMeas.norm.pow 2).measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint x)
    have hBig : (∫ x, H x ∂μ j) ≤ ((S j).card : ℝ) * D := by
      unfold H D
      rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hQ a b).1)]
      simp_rw [integral_finsetSum _ (fun b _ ↦ (hQ _ b).1), Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ (hQ a b).2
    have hSmall : (∫ x, ‖Z j x‖^2 ∂μ j) ≤ ((S j).card : ℝ) * D :=
      (integral_mono hI hH hPoint).trans hBig
    have hCard : ((S j).card : ℝ) ≤ (L j : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (S j)).trans_eq (Fintype.card_fin (L j))
    have hLpos : 0 < (L j : ℝ) := by unfold L; positivity
    constructor
    · simpa only [X, div_pow] using hI.div_const ((L j : ℝ)^2)
    · simp only [X, div_pow, integral_div]
      exact (div_le_div_of_nonneg_right (hSmall.trans (mul_le_mul_of_nonneg_right hCard hD))
        (sq_nonneg _)).trans_eq (by field_simp)
  have hScale : Tendsto (fun j ↦ (L j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j ↦ Nat.le_succ (l j)) hL))
  have hZero : Tendsto (fun j ↦ ∫ x, (X j x)^2 ∂μ j) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (hMoment.mono fun _ h ↦ h.2) ?_
    have hInv : Tendsto (fun j ↦ (L j : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hScale
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul D
  exact (tendsto_measureReal_abs_gt_of_tendsto_integral_sq μ X
    (hMoment.mono fun _ h ↦ h.1) hZero hε).congr' (Eventually.of_forall fun _ ↦ by
      simp only [X, abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))])

end NHBandPoisson
