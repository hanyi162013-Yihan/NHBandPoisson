module

public import NHBandPoisson.PoissonBandwidthErrorBounds
public import Mathlib.Topology.Algebra.Order.Field

/-! A submatrix occupying a positive asymptotic fraction of the sites
satisfies the same Poisson bandwidth condition. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_size_atTop_of_proportion {N M : ℕ → ℕ} {p : ℝ} (hp : 0<p)
    (hN : Tendsto N atTop atTop)
    (hP : Tendsto (fun n ↦ (M n:ℝ)/(N n:ℝ)) atTop (𝓝 p)) :
    Tendsto M atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  refine (Filter.Tendsto.pos_mul_atTop hp hP (tendsto_natCast_atTop_atTop.comp hN)).congr' ?_
  filter_upwards [hN.eventually_ge_atTop 1] with n hn
  change (M n:ℝ)/(N n:ℝ)*(N n:ℝ)=M n
  exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt (Nat.succ_le_iff.mp hn)))

theorem tendsto_poissonBandwidthRatio_of_proportion {W N M : ℕ → ℕ} {p : ℝ} (hp : 0<p)
    (hN : Tendsto N atTop atTop) (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (N n)) atTop (𝓝 0))
    (hMN : ∀ n,M n≤N n) (hP : Tendsto (fun n ↦ (M n:ℝ)/(N n:ℝ)) atTop (𝓝 p)) :
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (M n)) atTop (𝓝 0) := by
  let c := Real.sqrt (p/2)
  have hc : 0<c := Real.sqrt_pos_of_pos (half_pos hp)
  have hM : Tendsto M atTop atTop := tendsto_size_atTop_of_proportion hp hN hP
  have hBound : Tendsto (fun n ↦ c⁻¹*poissonBandwidthRatio (W n) (N n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hScale.const_mul c⁻¹
  refine squeeze_zero' ((hM.eventually_ge_atTop 1).mono
    (fun n hn ↦ poissonBandwidthRatio_nonneg (W n) hn)) ?_ hBound
  filter_upwards [hM.eventually_ge_atTop 1,hN.eventually_ge_atTop 1,
    (tendsto_order.mp hP).1 (p/2) (half_lt_self hp)] with n hMn hNn hPn
  have hMr : 0<(M n:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hMn)
  have hNr : 0<(N n:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hNn)
  have hLogM : 0≤Real.log (M n:ℝ) := Real.log_nonneg (by exact_mod_cast hMn)
  have hLogN : 0≤Real.log (N n:ℝ) := Real.log_nonneg (by exact_mod_cast hNn)
  have hLogs : Real.log (M n:ℝ)≤Real.log (N n:ℝ) :=
    Real.log_le_log hMr (by exact_mod_cast hMN n)
  have hRoot : c*Real.sqrt (N n:ℝ)≤Real.sqrt (M n:ℝ) := by
    have h := Real.sqrt_le_sqrt ((le_div_iff₀ hNr).mp hPn.le)
    rwa [Real.sqrt_mul (half_pos hp).le] at h
  have hDen : 0<c*Real.sqrt (N n:ℝ) := mul_pos hc (Real.sqrt_pos_of_pos hNr)
  unfold poissonBandwidthRatio
  calc
    _≤(W n:ℝ)*Real.log (N n:ℝ)^(3/2:ℝ)/Real.sqrt (M n:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hLogM hLogs (by norm_num)) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
    _≤(W n:ℝ)*Real.log (N n:ℝ)^(3/2:ℝ)/(c*Real.sqrt (N n:ℝ)) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hLogN _)) hDen hRoot
    _=_ := by rw [div_mul_eq_div_div_swap,mul_comm,div_eq_inv_mul]

end NHBandPoisson
