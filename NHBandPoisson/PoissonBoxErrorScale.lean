module

public import NHBandPoisson.PoissonBoxScale

/-! The two small parameters controlling loss and multiple hits for cut paths. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem poissonBoxErrorScale (N W : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log (N n:ℝ)^(3/2:ℝ)/Real.sqrt (N n:ℝ))
      atTop (𝓝 0)) :
    let q (n : ℕ) := (W n:ℝ)*(poissonPathBlocks (N n):ℝ)/(N n:ℝ)
    Tendsto q atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Real.sqrt (2*q n)*Real.log (2*(N n:ℝ))) atTop (𝓝 0) := by
  intro q
  have hScale := (poissonPathBlocks_scale_tendsto N W hN h).2
  have hq (n : ℕ) : 0≤q n := by dsimp [q]; positivity
  have hqLog : Tendsto (fun n ↦ q n*Real.log (N n:ℝ)^2) atTop (𝓝 0) := by
    convert hScale using 1
    ext n
    dsimp [q]
    ring
  have hq₀ : Tendsto q atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall hq) ?_ hqLog
    have hLarge := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).eventually_ge_atTop 1
    filter_upwards [hLarge] with n hn
    calc
      q n = q n * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hn) (hq n)
  have hqLog₂ : Tendsto (fun n ↦ 2*(q n*Real.log (N n:ℝ)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hqLog.const_mul (2:ℝ)
  have hLog := (Real.continuous_sqrt.tendsto 0).comp hqLog₂
  simp only [mul_zero,Real.sqrt_zero,Function.comp_apply] at hLog
  refine ⟨hq₀,?_⟩
  apply squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hLog.const_mul (2:ℝ))
  · filter_upwards [hN.eventually_ge_atTop 2] with n hn
    have hn' : (2:ℝ)≤N n := by exact_mod_cast hn
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))
  · filter_upwards [hN.eventually_ge_atTop 2] with n hn
    have hn' : (2:ℝ)≤N n := by exact_mod_cast hn
    have hn₀ : (0:ℝ)<N n := by linarith
    have hl : 0≤Real.log (N n:ℝ) := Real.log_nonneg (by linarith)
    have hcomp : Real.log (2*(N n:ℝ))≤2*Real.log (N n:ℝ) := by
      rw [Real.log_mul (by norm_num) hn₀.ne']
      linarith [Real.log_le_log (by norm_num) hn']
    calc
      _ ≤ Real.sqrt (2*q n)*(2*Real.log (N n:ℝ)) :=
        mul_le_mul_of_nonneg_left hcomp (Real.sqrt_nonneg _)
      _ = _ := by
        change _ = 2*Real.sqrt (2*(q n*Real.log (N n:ℝ)^2))
        rw [← mul_assoc 2 (q n),Real.sqrt_mul (by positivity : 0≤2*q n),Real.sqrt_sq hl]
        ring

end NHBandPoisson
