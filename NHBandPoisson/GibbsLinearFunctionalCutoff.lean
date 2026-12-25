module

public import NHBandPoisson.GibbsScoreCubeVaryingSlopeRates
public import NHBandPoisson.GibbsScoreCubeSublinearVaryingSlopeRates
public import NHBandPoisson.PinnedRingGibbsQuadraticComparison

/-! Logarithmic cube cutoffs suffice for linear observations whose
inverse-Hessian directions grow more slowly than the width scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_sqrtWidth_gibbsLogCutoff_atTop {δ : ℝ} (hδ : 0 < δ)
    (W M : ℕ → ℝ) (hWidth : Tendsto W atTop atTop) (hW : ∀ n, 0 < W n) (hM : ∀ n, 0 ≤ M n) :
    Tendsto (fun n ↦ Real.sqrt (W n)*gibbsIncrementRadius δ (W n) (M n) (2*Real.log (W n)))
      atTop atTop := by
  have hLog := Real.tendsto_log_atTop.comp hWidth
  have h₁ := Real.tendsto_sqrt_atTop.comp (hLog.const_mul_atTop (by norm_num : (0:ℝ) < 56))
  have h := h₁.const_mul_atTop (show 0 < 1000/δ by positivity)
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [hLog.eventually_ge_atTop (0:ℝ)] with n hn
  change (1000/δ)*Real.sqrt (56*Real.log (W n)) ≤
    Real.sqrt (W n)*gibbsIncrementRadius δ (W n) (M n) (2*Real.log (W n))
  have hEq : Real.sqrt (W n)*Real.sqrt (28*(2*Real.log (W n))/W n) =
      Real.sqrt (56*Real.log (W n)) := by
    rw [← Real.sqrt_mul (hW n).le]
    congr 1
    field_simp [(hW n).ne']
    ring
  rw [← hEq]
  unfold gibbsIncrementRadius
  have he : Real.sqrt (W n)*(1000*(2*M n/W n+Real.sqrt (28*(2*Real.log (W n))/W n))/δ) =
      (1000/δ)*(Real.sqrt (W n)*(2*M n/W n)+
        Real.sqrt (W n)*Real.sqrt (28*(2*Real.log (W n))/W n)) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity [hM n,hW n])) (by positivity)

set_option maxHeartbeats 5400000 in
theorem tendsto_linearFunctional_gibbsLogCutoff_error
    {δ C D s : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hD : 0 ≤ D) (hs : 0 ≤ s)
    (W M K : ℕ → ℝ) (hWidth : Tendsto W atTop atTop)
    (hW : ∀ n, 0 < W n) (hM : ∀ n, 0 ≤ M n) (hK : ∀ n, 0 ≤ K n)
    (hGap : ∀ᶠ n in atTop, M n < W n/2)
    (hRate : Tendsto (fun n ↦ (M n+Real.log (W n))*K n/Real.sqrt (W n)) atTop (𝓝 0)) :
    let r (n : ℕ) := gibbsIncrementRadius δ (W n) (M n) (2*Real.log (W n))
    Tendsto (fun n ↦ (W n*C*((1+2*D)*r n)^2+M n)*(K n*s/Real.sqrt (W n))) atTop (𝓝 0) := by
  intro r
  let B := 112*(1000/δ)^2
  let A := C*(1+2*D)^2*B+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT := hRate.const_mul (A*s)
  rw [mul_zero] at hT
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity [hW n,hM n,hK n]) ?_ hT
  filter_upwards [hWidth.eventually_ge_atTop (Real.exp 1),hGap] with n hLarge hGap'
  have hM' : M n/W n ≤ 1 := (div_le_one (hW n)).mpr (by linarith only [hGap',hW n])
  have hLog : 0 ≤ Real.log (W n) := Real.log_nonneg
    ((Real.one_le_exp (by norm_num : 0 ≤ (1:ℝ))).trans hLarge)
  have hR := width_mul_gibbsIncrementRadius_log_cutoff_sq_le hδ hLarge (hM n) hM'
  have hWR : W n*C*((1+2*D)*r n)^2 ≤
      (C*(1+2*D)^2*B)*(M n+Real.log (W n)) := by
    have h := mul_le_mul_of_nonneg_left hR (show 0 ≤ C*(1+2*D)^2 by positivity)
    dsimp [r,B]
    convert h using 1 <;> ring
  have hE : W n*C*((1+2*D)*r n)^2+M n ≤ A*(M n+Real.log (W n)) := by
    dsimp [A]
    nlinarith only [hWR,hLog]
  apply (mul_le_mul_of_nonneg_right hE (by positivity [hK n,hW n])).trans_eq
  ring

end NHBandPoisson
