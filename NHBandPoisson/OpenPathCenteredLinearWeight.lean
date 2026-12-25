module

public import NHBandPoisson.OpenPathFlatGaussianWeightedTail
public import NHBandPoisson.OpenPathFlatClippedGaussianMoment

/-! A linear tilt keeps the centered log-density exponential bound
available for Cauchy--Schwarz on Gaussian shell events. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

theorem exists_openPathFlatGaussian_centered_exp_weight_sq_le
    {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℝ) (_hF : Measurable F)
      {B L : ℝ}, (∀ x, |F x| ≤ B) → 0 ≤ L →
      (∀ x y, |F x - F y| ≤ L * ∑ i, |x i - y i|) →
      ∀ V : (Fin (n + 1) → ℝ) → ℝ, Measurable V →
      let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
      Integrable (fun x ↦ Real.exp (4 * V x)) μ →
      let m := ∫ x, F x ∂μ
      let ψ (x : Fin (n + 1) → ℝ) := Real.exp (F x - m + V x)
      Integrable (fun x ↦ ψ x ^ 2) μ ∧
        (∫ x, ψ x ^ 2 ∂μ) ≤ Real.exp (8 * ((n + 1 : ℕ) : ℝ) * (L * K) ^ 2) *
          Real.sqrt (∫ x, Real.exp (4 * (V x)) ∂μ) := by
  obtain ⟨K, hK, hMoment⟩ := exists_integral_exp_centered_openPathFlat_lipschitz_le hq hq'
  refine ⟨K, hK, ?_⟩
  intro n F hF B L hB hL hLip V hV μ hVI m ψ
  let X := Fin (n + 1) → ℝ
  let A (x : X) := Real.exp (2 * (F x - m))
  let H (x : X) := Real.exp (2 * (V x))
  have hA : Measurable A := ((hF.sub_const m).const_mul 2).exp
  have hH : Measurable H := (hV.const_mul 2).exp
  let _ : IsProbabilityMeasure μ := by
    unfold μ
    rw [openPathFlatQuadraticIncrementLaw]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hEq (x : X) : A x ^ 2 = Real.exp (4 * (F x - m)) := by
    unfold A
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hEq' (x : X) : H x ^ 2 = Real.exp (4 * (V x)) := by
    unfold H
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hL₂ : Integrable (fun x ↦ A x ^ 2) μ := by
    simp_rw [hEq]
    refine integrable_exp_of_measurable_abs_le ((hF.sub_const m).const_mul 4) (M := 4 * (B + |m|)) fun x ↦ ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hB x) le_rfl)) (by norm_num)
  have hH₂ : Integrable (fun x ↦ H x ^ 2) μ := by
    simp_rw [hEq']
    exact hVI
  have hA₂ := (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr hL₂
  have hHL₂ := (memLp_two_iff_integrable_sq hH.aestronglyMeasurable).mpr hH₂
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ (fun _ ↦ (Real.exp_pos _).le : ∀ x, 0 ≤ A x))
    (ae_of_all μ (fun _ ↦ (Real.exp_pos _).le : ∀ x, 0 ≤ H x))
    (show MemLp A (ENNReal.ofReal 2) μ from by simpa using hA₂)
    (show MemLp H (ENNReal.ofReal 2) μ from by simpa using hHL₂)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have hProd (x : X) : ψ x ^ 2 = A x * H x := by
    unfold ψ A H
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hProd]
  refine ⟨hA₂.integrable_mul hHL₂, hCS.trans ?_⟩
  change Real.sqrt (∫ x, A x ^ 2 ∂μ) * Real.sqrt (∫ x, H x ^ 2 ∂μ) ≤ _
  simp_rw [hEq, hEq']
  have hC := Real.sqrt_le_sqrt (hMoment n hL hF hB hLip 4)
  rw [← Real.exp_half] at hC
  have hC' : Real.sqrt (∫ x, Real.exp (4 * (F x - m)) ∂μ) ≤
      Real.exp (8 * ((n + 1 : ℕ) : ℝ) * (L * K) ^ 2) :=
    hC.trans_eq (by congr 1; ring)
  exact mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)

theorem exists_openPathFlatGaussian_centered_linear_weight_sq_le
    {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} (F : (Fin (n + 1) → ℝ) → ℝ) (_hF : Measurable F)
      {B L : ℝ}, (∀ x, |F x| ≤ B) → 0 ≤ L →
      (∀ x y, |F x - F y| ≤ L * ∑ i, |x i - y i|) →
      ∀ v : Fin (n + 1) → ℝ,
      let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
      let m := ∫ x, F x ∂μ
      let ψ (x : Fin (n + 1) → ℝ) := Real.exp (F x - m + v ⬝ᵥ x)
      Integrable (fun x ↦ ψ x ^ 2) μ ∧
        (∫ x, ψ x ^ 2 ∂μ) ≤ Real.exp (8 * ((n + 1 : ℕ) : ℝ) * (L * K) ^ 2) *
          Real.sqrt (∫ x, Real.exp (4 * (v ⬝ᵥ x)) ∂μ) := by
  obtain ⟨K, hK, hBound⟩ := exists_openPathFlatGaussian_centered_exp_weight_sq_le hq hq'
  refine ⟨K, hK, ?_⟩
  intro n F hF B L hB hL hLip v μ m ψ
  let f (x : Fin (n + 1) → ℝ) := v ⬝ᵥ x
  have hf : Measurable f := by unfold f dotProduct; fun_prop
  have ht : Integrable (fun x ↦ Real.exp (4 * f x)) μ :=
    (openPathFlatGaussian_linearExpMoment (by linarith only [hq] : 0 ≤ q)
      (by linarith only [hq'] : q < 1) v 4).1
  exact hBound F hF hB hL hLip f hf ht

end NHBandPoisson
