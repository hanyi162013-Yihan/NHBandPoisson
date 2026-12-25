module

public import NHBandPoisson.CrossoverCompactCubicTemporalSum

/-! Uniform geometric tails for varying compact filter parameters. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_pow_varying_crossoverCompact {r : ℕ→ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) (hr₀ : |r₀|<1) {N : ℕ→ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (r n)^(N n)) atTop (𝓝 0) := by
  obtain ⟨s,hs₀,hs⟩ := exists_between hr₀
  have hs' : 0≤s := (abs_nonneg r₀).trans hs₀.le
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hs' hs).comp hN
  have hB : ∀ᶠ n in atTop,|(r n)^(N n)|≤s^(N n) := by
    filter_upwards [hr.abs.eventually_le_const hs₀] with n hn
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hn _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h.neg) h
    (hB.mono fun _ hn ↦ (abs_le.mp hn).1) (hB.mono fun _ hn ↦ (abs_le.mp hn).2)

theorem tendsto_sum_range_geometric_succ_varying {r : ℕ→ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) (hr₀ : |r₀|<1) {N : ℕ→ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ ∑ i∈Finset.range (N n),(r n)^(i+1)) atTop (𝓝 (r₀/(1-r₀))) := by
  have hP := tendsto_pow_varying_crossoverCompact hr hr₀ hN
  have h₀ : 1-r₀≠0 := by have h := (abs_lt.mp hr₀).2; linarith
  have h := (hr.mul (hP.const_sub 1)).div (hr.const_sub 1) h₀
  rw [sub_zero,mul_one] at h
  refine h.congr' ?_
  filter_upwards [hr.abs.eventually_lt_const hr₀] with n hn
  have hn' : 1-r n≠0 := by have h := (abs_lt.mp hn).2; linarith
  have hS : (∑ i∈Finset.range (N n),(r n)^i)=(1-(r n)^(N n))/(1-r n) :=
    (eq_div_iff hn').mpr (geom_sum_mul_neg _ _)
  change r n*(1-(r n)^(N n))/(1-r n)=_
  simp_rw [pow_succ,← Finset.sum_mul,hS]
  ring

end NHBandPoisson
