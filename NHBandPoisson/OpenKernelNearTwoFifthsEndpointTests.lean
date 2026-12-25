module

public import NHBandPoisson.OpenKernelNearTwoFifthsWeightedReadout
public import NHBandPoisson.OpenPathBoundaryTiltEndpointLaw

/-! Tests of the endpoint sum use the exact centered Gaussian endpoint,
even when the reference increment law has a nonzero boundary tilt. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem exists_openKernelBoundaryTilt_sum_test_weight_and_limit
    (m w : ℕ → ℕ) (z : ℕ → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (F : ℕ → ℝ → ℝ) (hF : ∀ n, Measurable (F n)) {J : ℝ}
    (hWeight : ∀ᶠ n in atTop,
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      Integrable (fun x ↦ F n (∑ i, x i) ^ 2) μ ∧ (∫ x, F n (∑ i, x i) ^ 2 ∂μ) ≤ J)
    {l : ℝ} (hG : Tendsto (fun n ↦ ∫ x, F n (∑ i, x i)
      ∂((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp))) atTop (𝓝 l)) :
    let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
    let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
    let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
    let χ (n : ℕ) (x : Fin (m n + 1) → ℝ) := F n (∑ i, x i)
    ∃ J' : ℝ,
      (∀ᶠ n in atTop, Integrable (fun x ↦ (Real.exp (v n ⬝ᵥ x) * χ n x) ^ 2) (μ n) ∧
        (∫ x, (Real.exp (v n ⬝ᵥ x) * χ n x) ^ 2 ∂μ n) ≤ J') ∧
      Tendsto (fun n ↦ ∫ x, χ n x
        ∂(openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n) :
          Measure (Fin (m n + 1) → ℝ))) atTop (𝓝 l) := by
  intro W v μ χ
  let a (n : ℕ) := ((5 * ‖z n‖ ^ 2 - 2) / 12) * Real.sqrt (W n)
  let S (n : ℕ) (x : Fin (m n + 1) → ℝ) := ∑ i, x i
  have hS (n : ℕ) : Measurable (S n) := by unfold S; fun_prop
  have hv : ∀ᶠ n in atTop, (∑ i, |v n i|) ≤ B := by
    filter_upwards [hRadius] with n hn
    exact (sum_abs_openKernelBoundaryTiltVector_le _ _ _).trans
      ((mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 5 / 6)).trans (by linarith only [hB]))
  obtain ⟨D, hD, hMoment⟩ := exists_openPathFlatGaussian_linearExpMoment_le
    (q := 2 / 5) (by norm_num) (by norm_num)
  let J' := Real.exp (2 * D * B ^ 2) * J
  have hW : ∀ᶠ n in atTop, Integrable (fun x ↦ (Real.exp (v n ⬝ᵥ x) * χ n x) ^ 2) (μ n) ∧
      (∫ x, (Real.exp (v n ⬝ᵥ x) * χ n x) ^ 2 ∂μ n) ≤ J' := by
    filter_upwards [hv, hWeight] with n hvn hIn
    have hExp : (∫ x, Real.exp (2 * (v n ⬝ᵥ x)) ∂μ n) ≤ Real.exp (2 * D * B ^ 2) := by
      refine (hMoment (v n) 2).trans (Real.exp_le_exp.mpr ?_)
      have hPow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hvn 2
      calc
        _ ≤ D * B ^ 2 * (2 : ℝ) ^ 2 / 2 := by gcongr
        _ = _ := by ring
    have he : ((2 * a n) • openPathBoundaryDifference (m n)) = (2 : ℝ) • v n := by
      change _ = (2 : ℝ) • (a n • openPathBoundaryDifference (m n))
      rw [smul_smul]
    have h := openPathFlatGaussian_boundaryTilt_sum_test (m n) (2 * a n) ((hF n).pow_const 2) hIn.1
    change Integrable (fun x ↦ Real.exp (((2 * a n) • openPathBoundaryDifference (m n)) ⬝ᵥ x) *
        χ n x ^ 2) (μ n) ∧ _ at h
    simp_rw [he, smul_dotProduct, smul_eq_mul] at h
    have hSq (x : Fin (m n + 1) → ℝ) :
        (Real.exp (v n ⬝ᵥ x) * χ n x) ^ 2 = Real.exp (2 * (v n ⬝ᵥ x)) * χ n x ^ 2 := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, two_mul]
    simp only [hSq]
    refine ⟨h.1, h.2.trans_le ?_⟩
    exact mul_le_mul hExp hIn.2 (integral_nonneg fun _ ↦ sq_nonneg _) (Real.exp_pos _).le
  have hG' : Tendsto (fun n ↦ ∫ x, χ n x
      ∂(openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n) :
        Measure (Fin (m n + 1) → ℝ))) atTop (𝓝 l) := by
    refine hG.congr fun n ↦ ?_
    let Q := openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n)
    have hMap : (Q : Measure (Fin (m n + 1) → ℝ)).map (S n) = (μ n).map (S n) := by
      have h₁ := openPathFlatLinearTiltedIncrementLaw_map_sum_boundaryDifference (m n) (a n)
      have h₂ := openPathFlatQuadraticIncrementLaw_map_ofLp_sum (q := 2 / 5) (by norm_num) (by norm_num) (m n)
      exact h₁.trans h₂.symm
    change (∫ x, F n (S n x) ∂μ n) = (∫ x, F n (S n x) ∂(Q : Measure _))
    rw [← integral_map (hS n).aemeasurable (hF n).aestronglyMeasurable, ← hMap,
      integral_map (hS n).aemeasurable (hF n).aestronglyMeasurable]
  exact ⟨J', hW, hG'⟩

theorem tendsto_integral_scaledOpenPinnedKernel_sum_test_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRadius : ∀ᶠ n in atTop, Real.sqrt ((w n + 2 : ℕ) : ℝ) * |‖z n‖ ^ 2 - 2 / 5| ≤ B)
    (F : ℕ → ℝ → ℝ) (hF : ∀ n, Measurable (F n)) (hF₀ : ∀ n u, 0 ≤ F n u)
    {K t J : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) (_hJ : 0 ≤ J)
    (hBound : ∀ᶠ n in atTop, ∀ x : Fin (m n + 1) → ℝ, F n (∑ i, x i) ≤
      K * Real.exp (t * ((Real.sqrt ((w n + 2 : ℕ) : ℝ))⁻¹ * ∑ i, |x i|)) /
        (((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)))
    (hWeight : ∀ᶠ n in atTop,
      let μ := (openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp)
      Integrable (fun x ↦ F n (∑ i, x i) ^ 2) μ ∧ (∫ x, F n (∑ i, x i) ^ 2 ∂μ) ≤ J)
    {l : ℝ} (hG : Tendsto (fun n ↦ ∫ x, F n (∑ i, x i)
      ∂((openPathFlatQuadraticIncrementLaw (2 / 5) 1 (m n)).map (fun x ↦ x.ofLp))) atTop (𝓝 l)) :
    (∀ᶠ n in atTop, Integrable (fun x ↦ F n (∑ i, x i))
        (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ))) ∧
      Tendsto (fun n ↦ ∫ x, F n (∑ i, x i)
        ∂(scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure (Fin (m n + 1) → ℝ)))
        atTop (𝓝 l) := by
  obtain ⟨J', hW, hG'⟩ := exists_openKernelBoundaryTilt_sum_test_weight_and_limit
    m w z hB hRadius F hF hWeight hG
  let χ (n : ℕ) (x : Fin (m n + 1) → ℝ) := F n (∑ i, x i)
  have hχ (n : ℕ) : Measurable (χ n) := (hF n).comp (by fun_prop)
  exact tendsto_integral_scaledOpenPinnedKernel_nearTwoFifths_of_threeFifthsWidth
    m w hw z hScale hB hRadius χ hχ (fun n x ↦ hF₀ n _) hK ht hBound hW hG'

end NHBandPoisson
