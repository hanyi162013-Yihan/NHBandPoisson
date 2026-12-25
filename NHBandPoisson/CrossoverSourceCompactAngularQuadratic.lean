module

public import NHBandPoisson.CrossoverSourceCompactMatrixSubarc
public import NHBandPoisson.CrossoverSourceAngularInverseTaylor
public import NHBandPoisson.GinibreCayleyMeasurable

/-! The inverse-angular quadratic has bounded free two-step variance
under a fourth-moment bound for the standardized logarithms. This
gives its centered subarc limit under the compact heat bridge. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem continuous_crossoverSourceAngularInverseQuadratic :
    Continuous (fun z : M × M ↦ crossoverSourceAngularInverseQuadratic z.1 z.2) := by
  simp_rw [crossoverSourceAngularInverseQuadratic_eq]
  fun_prop

theorem measurable_crossoverSourceAngularInverseQuadratic
    {Ω : Type*} [MeasurableSpace Ω] {A B : Ω → M} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ crossoverSourceAngularInverseQuadratic (A x) (B x)) := by
  simp_rw [crossoverSourceAngularInverseQuadratic_eq, pow_two]
  have hA₂ := ginibreMeasurable_matrix_mul hA hA
  have hB₂ := ginibreMeasurable_matrix_mul hB hB
  have hEntry {T : Ω → M} (hT : Measurable T) (i j : Fin k) :
      Measurable (fun x ↦ T x i j) := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hT)
  have hD : Measurable (fun x ↦ A x - B x) := Measurable.of_eval fun i ↦
    Measurable.of_eval fun j ↦ (hEntry hA i j).sub (hEntry hB i j)
  have hD₂ := ginibreMeasurable_matrix_mul hD hD
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact (((hEntry hA₂ i j).add (hEntry hB₂ i j)).const_mul (1 / 6 : ℂ)).sub
    ((hEntry hD₂ i j).const_mul (1 / 9 : ℂ))

theorem norm_crossoverSourceAngularInverseQuadratic_le (X Y : M) :
    ‖crossoverSourceAngularInverseQuadratic X Y‖ ≤ (k : ℝ) * (‖X‖^2 + ‖Y‖^2) := by
  rw [crossoverSourceAngularInverseQuadratic_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  norm_num only [norm_div, norm_one, Complex.norm_ofNat]
  have hPow (A : M) : ‖A^2‖ ≤ (k : ℝ) * ‖A‖^2 := by
    rw [pow_two A, pow_two ‖A‖, ← mul_assoc]
    exact norm_mul_matrix_entrywise_le _ _
  have h₁ : ‖X^2 + Y^2‖ ≤ (k : ℝ) * (‖X‖^2 + ‖Y‖^2) :=
    (norm_add_le _ _).trans ((add_le_add (hPow _) (hPow _)).trans_eq (by ring))
  have h₂ : ‖(X - Y)^2‖ ≤ 2 * ((k : ℝ) * (‖X‖^2 + ‖Y‖^2)) := by
    refine (hPow _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le X Y) 2) (Nat.cast_nonneg _)).trans ?_)
    have h := mul_le_mul_of_nonneg_left (show (‖X‖ + ‖Y‖)^2 ≤ 2 * (‖X‖^2 + ‖Y‖^2) by
      nlinarith only [sq_nonneg (‖X‖ - ‖Y‖)]) (Nat.cast_nonneg k)
    exact h.trans_eq (by ring)
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans ?_
  nlinarith only [show 0 ≤ (k : ℝ) * (‖X‖^2 + ‖Y‖^2) by positivity]

set_option maxHeartbeats 1600000 in
theorem memLp_and_variance_crossoverSourceAngularInverseQuadratic_free
    {μ : Measure U} [IsProbabilityMeasure μ] (ζ : U → M) (hζ : Measurable ζ)
    {C : ℝ} (hI : Integrable (fun u ↦ ‖ζ u‖^4) μ) (hC : (∫ u, ‖ζ u‖^4 ∂μ) ≤ C)
    (i b : Fin k) (s : Fin 2) :
    let P := Measure.pi (fun _ : Fin 2 ↦ μ)
    let f (x : Fin 2 → U) := crossoverSourceComplexReadout s
      (crossoverSourceAngularInverseQuadratic (ζ (x 0)) (ζ (x 1)) i b)
    MemLp f 2 P ∧ variance f P ≤ 4 * (k : ℝ)^2 * C := by
  intro P f
  let F (x : Fin 2 → U) := crossoverSourceAngularInverseQuadratic (ζ (x 0)) (ζ (x 1))
  have hζa (a : Fin 2) : Measurable (fun x : Fin 2 → U ↦ ζ (x a)) :=
    hζ.comp (measurable_pi_apply a)
  have hF : Measurable F := measurable_crossoverSourceAngularInverseQuadratic (hζa 0) (hζa 1)
  have hProj : Continuous (fun A : M ↦ A i b) :=
    (continuous_apply b).comp (continuous_apply i)
  have hFb : Measurable (fun x : Fin 2 → U ↦ F x i b) := hProj.measurable.comp hF
  have hf : Measurable f := by
    change Measurable ((crossoverSourceComplexReadout s) ∘ fun x : Fin 2 → U ↦ F x i b)
    exact (crossoverSourceComplexReadout s).continuous.measurable.comp hFb
  let v (a : Fin 2) (x : Fin 2 → U) := ‖ζ (x a)‖^4
  have hv (a : Fin 2) : Integrable (v a) P :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) a).integrable_comp_of_integrable hI
  have hInt (a : Fin 2) : (∫ x, v a x ∂P) ≤ C := by
    have hEval : MeasurePreserving (fun x : Fin 2 → U ↦ x a) P μ :=
      measurePreserving_eval (fun _ : Fin 2 ↦ μ) a
    have hEvalM : AEStronglyMeasurable (fun u ↦ ‖ζ u‖^4) (P.map (fun x ↦ x a)) :=
      hEval.map_eq.symm ▸ hI.aestronglyMeasurable
    have h := integral_map hEval.aemeasurable hEvalM
    rw [hEval.map_eq] at h
    exact h.symm.trans_le hC
  let D (x : Fin 2 → U) := 2 * (k : ℝ)^2 * (v 0 x + v 1 x)
  have hD : Integrable D P := ((hv 0).add (hv 1)).const_mul _
  have hPoint (x : Fin 2 → U) : (f x)^2 ≤ D x := by
    have hRead : |f x| ≤ ‖F x‖ := by
      refine (show |crossoverSourceComplexReadout s (F x i b)| ≤ ‖F x i b‖ by
        fin_cases s
        · simpa [crossoverSourceComplexReadout] using Complex.abs_re_le_norm (F x i b)
        · simpa [crossoverSourceComplexReadout] using Complex.abs_im_le_norm (F x i b)).trans
          (Matrix.norm_entry_le_entrywise_sup_norm (F x) (i := i) (j := b))
    have hQ : ‖F x‖ ≤ (k : ℝ) * (‖ζ (x 0)‖^2 + ‖ζ (x 1)‖^2) :=
      norm_crossoverSourceAngularInverseQuadratic_le _ _
    rw [← sq_abs (f x)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hRead.trans hQ) 2).trans ?_
    let x₀ := ‖ζ (x 0)‖
    let x₁ := ‖ζ (x 1)‖
    change ((k : ℝ) * (x₀^2 + x₁^2))^2 ≤ 2 * (k : ℝ)^2 * (x₀^4 + x₁^4)
    rw [mul_pow]
    have h := mul_le_mul_of_nonneg_left
      (show (x₀^2 + x₁^2)^2 ≤ 2 * (x₀^4 + x₁^4) by nlinarith only [sq_nonneg (x₀^2 - x₁^2)])
      (sq_nonneg (k : ℝ))
    exact h.trans_eq (by ring)
  have hi : Integrable (fun x ↦ (f x)^2) P := hD.mono'
    (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint x)
  have hLp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi
  refine ⟨hLp, ?_⟩
  rw [variance_eq_sub hLp]
  refine (sub_le_self _ (sq_nonneg _)).trans ((integral_mono hi hD hPoint).trans ?_)
  unfold D
  rw [integral_const_mul, integral_add (hv 0) (hv 1)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hInt 0) (hInt 1)) (by positivity)).trans_eq (by ring)

end NHBandPoisson
