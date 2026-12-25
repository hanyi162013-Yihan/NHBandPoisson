module

public import NHBandPoisson.PoissonSwitchFourthPowerConcentration

/-! The maximum unit count is negligible on the diffusive scale.
The almost-sure fourth-power range estimate gives this for every length. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_eventually_poissonUnitSwitchCount_div_sqrt_lt :
    ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ j < n,
      (poissonUnitSwitchCount (j:ℝ) p:ℝ)/Real.sqrt (n:ℝ) < ε := by
  let u (n : ℕ) := Real.sqrt (Real.sqrt (n:ℝ))
  let k (n : ℕ) := ⌊u n⌋₊
  have hu (n : ℕ) : 0 ≤ u n := Real.sqrt_nonneg _
  have hU (n : ℕ) : (u n)^2 = Real.sqrt (n:ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hN (n : ℕ) : (u n)^4 = (n:ℝ) := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hU,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hK : Tendsto k atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hKN n : n < (k n+1)^4 := by
    have h : (n:ℝ) < ((k n:ℝ)+1)^4 := by
      rw [← hN n]
      exact pow_lt_pow_left₀ (Nat.lt_floor_add_one (u n)) (hu n) (by decide)
    exact_mod_cast h
  have hLo n : ((k n:ℕ):ℝ)^2 ≤ Real.sqrt (n:ℝ) := by
    rw [← hU n]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (hu n)) 2
  have hVan : Tendsto (fun n : ℕ ↦ (2:ℝ)/(k n:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hK).const_div_atTop 2
  filter_upwards [ae_eventually_unitSwitchCount_le_on_fourth_power_ranges] with p hp
  intro ε hε
  filter_upwards [hK.eventually hp,hK.eventually (eventually_ge_atTop (1:ℕ)),
    hVan.eventually (gt_mem_nhds hε)] with n hn hk hεn
  intro j hj
  have hCount := hn j (Finset.mem_range.mpr (hj.trans (hKN n)))
  have hKR : (1:ℝ) ≤ k n := by exact_mod_cast hk
  have hk' : 0 < (k n:ℝ) := zero_lt_one.trans_le hKR
  calc
    _ ≤ ((k n:ℝ)+1)/Real.sqrt (n:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hCount)
      (Real.sqrt_nonneg _)
    _ ≤ ((k n:ℝ)+1)/(k n:ℝ)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (hLo n)
    _ ≤ 2/(k n:ℝ) := by
      rw [show (2:ℝ)/(k n:ℝ) = (2*(k n:ℝ))/(k n:ℝ)^2 by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ < ε := hεn

end NHBandPoisson.PlanarPoissonSample
