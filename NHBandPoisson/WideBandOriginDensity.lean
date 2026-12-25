module

public import NHBandPoisson.GinibreProcessConvergence
public import NHBandPoisson.OriginDensityLimit

/-! The already checked origin density comparison verifies the
one-point Ginibre normalization at the origin in the wide regime. -/

@[expose] public noncomputable section

open Filter
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_finiteRingDensity_at_zero_of_wideBand
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hWide : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop) :
    Tendsto (fun n ↦ (finiteRingDensity (W n) (L n) 0).toReal) atTop (𝓝 (1/Real.pi)) := by
  let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
  let s (n : ℕ) := ginibreUnfoldingScale (W n) (L n)
  have hN' : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hs (n : ℕ) : 1 ≤ s n := by
    have hN₁ : 1 ≤ W n * L n := Nat.mul_pos (hW n) (by have := hL n; omega)
    change 1 ≤ Real.sqrt (N n)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ N n by
      change (1:ℝ) ≤ ((W n*L n:ℕ):ℝ)
      exact_mod_cast hN₁)
  have hs' (n : ℕ) : 0 < s n := zero_lt_one.trans_le (hs n)
  have hWidth : Tendsto W atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [hWide.eventually_ge_atTop (k:ℝ)] with n hn
    have h : (W n:ℝ)/s n ≤ W n :=
      div_le_self (by positivity) (hs n)
    exact_mod_cast hn.trans h
  have hLogS : Tendsto (fun n ↦ Real.log (N n)/s n) atTop (𝓝 0) := by
    simpa only [s,ginibreUnfoldingScale,N,Function.comp_def,Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).tendsto_div_nhds_zero.comp hN'
  have hLog : Tendsto (fun n ↦ Real.log (N n)/(W n:ℝ)) atTop (𝓝 0) := by
    have h := hLogS.mul (tendsto_ginibreCorrelationErrorScale_zero W L hWide)
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    change Real.log (N n)/s n * (s n/(W n:ℝ)) = _
    have hWp : 0 < W n := hW n
    have hWr : (W n:ℝ) ≠ 0 := by exact_mod_cast hWp.ne'
    field_simp [(hs' n).ne',hWr]
  let W₀ (n : ℕ) := W n-2
  let L₀ (n : ℕ) := L n-1
  have hW₀ : ∀ᶠ n in atTop, W₀ n+2 = W n :=
    (hWidth.eventually_ge_atTop 2).mono fun n hn ↦ Nat.sub_add_cancel hn
  have hL₀ (n : ℕ) : L₀ n+1 = L n :=
    Nat.sub_add_cancel ((by decide : 1 ≤ 4).trans (hL n))
  have hLog₀ : Tendsto (fun n ↦ Real.log ((((W₀ n+2)*(L₀ n+1):ℕ):ℝ))/((W₀ n+2:ℕ):ℝ))
      atTop (𝓝 0) :=
    hLog.congr' (hW₀.mono fun n hn ↦ by
      change Real.log (N n)/(W n:ℝ) = Real.log ((((W₀ n+2)*(L₀ n+1):ℕ):ℝ))/((W₀ n+2:ℕ):ℝ)
      rw [hn,hL₀])
  exact (tendsto_finiteRingDensity_at_zero_of_logSize W₀ L₀ (hWidth.congr' (hW₀.mono fun _ hn ↦ hn.symm))
    (Eventually.of_forall fun n ↦ by rw [hL₀]; exact hL n) hLog₀).congr'
    (hW₀.mono fun n hn ↦ by
      change (finiteRingDensity (W₀ n+2) (L₀ n+1) 0).toReal = (finiteRingDensity (W n) (L n) 0).toReal
      rw [hn,hL₀])

end NHBandPoisson
