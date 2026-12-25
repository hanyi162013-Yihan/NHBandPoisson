module

public import NHBandPoisson.PoissonBandwidthQuarterRoot
public import NHBandPoisson.PoissonBoxErrorScale

/-! Under Theorem 1.4's scale the finite-size error bounds apply
eventually with the prescribed rounded lengths. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem eventually_poissonQuarterRoot_conditions
    {a α c δ : ℝ} (ha : 0<a) (hα : 0<α) (hδ : 0<δ)
    (T : ℝ) (M : ℕ) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    let N (n : ℕ) := W n*L n
    let k (n : ℕ) := poissonPathBlocks (N n)
    let h (n : ℕ) := poissonCollarBlocks a (W n) (N n)
    let β (n : ℕ) := poissonBandwidthRatio (W n) (N n)
    let q (n : ℕ) := (W n:ℝ)*(k n:ℝ)/(N n:ℝ)
    ∀ᶠ n in atTop,6≤L n ∧ 4≤N n ∧ 1≤Real.log (N n:ℝ) ∧
      2*h n+2*h n<L n ∧ 2*h n≤k n ∧ k n≤L n ∧ M≤2*h n ∧
      β n≤1 ∧ (636+1)*β n≤α ∧ T*Real.sqrt (q n/c)≤δ/16 := by
  intro N k h β q
  obtain ⟨hTop,_,_,hLengths⟩ := poissonCollarBlocks_scale ha W L hW hL hN hScale
  have hLog : Tendsto (fun n ↦ Real.log (N n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hαβ : Tendsto (fun n ↦ (636+1)*β n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hScale.const_mul (636+1:ℝ)
  have hq : Tendsto q atTop (𝓝 0) := (poissonBoxErrorScale N W hN hScale).1
  have hqc : Tendsto (fun n ↦ q n/c) atTop (𝓝 0) := by simpa only [zero_div] using hq.div_const c
  have hSq : Tendsto (fun n ↦ Real.sqrt (q n/c)) atTop (𝓝 0) := by
    have he := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hqc
    change Tendsto (fun n ↦ Real.sqrt (q n/c)) atTop (𝓝 (Real.sqrt 0)) at he
    simpa only [Real.sqrt_zero] using he
  have hGeom : Tendsto (fun n ↦ T*Real.sqrt (q n/c)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hSq.const_mul T
  filter_upwards [hTop.eventually_ge_atTop (max M 2),hLengths,hN.eventually_ge_atTop 4,
    hLog.eventually_ge_atTop 1,(tendsto_order.mp hScale).2 1 zero_lt_one,
    (tendsto_order.mp hαβ).2 α hα,(tendsto_order.mp hGeom).2 (δ/16) (by positivity)] with
    n hH hSizes hN₄ hLog₁ hβ hβα hG
  have hH' : max M 2≤h n := hH
  have hH₁ : M≤h n := (le_max_left _ _).trans hH'
  have hH₂ : 2≤h n := (le_max_right _ _).trans hH'
  obtain ⟨_,hk₁,hk₂,hL₂⟩ := hSizes
  change 2*h n+2*h n<L n at hL₂
  exact ⟨by omega,hN₄,hLog₁,hL₂,hk₁,hk₂,by omega,hβ.le,hβα.le,hG.le⟩

end NHBandPoisson
