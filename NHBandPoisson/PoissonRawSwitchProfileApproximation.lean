module

public import NHBandPoisson.PoissonInterpolatedSwitchMarginals
public import NHBandPoisson.PoissonUnitSwitchMax
public import NHBandPoisson.UnitMeshMonotoneApproximation

/-! The actual centered cumulative counts and their interpolations
are uniformly close almost surely on the diffusive scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_abs_poissonInterpolatedCenteredSwitchPath_sub_le_of_unitCount_bound :
    ∀ᵐ p ∂law, ∀ (n : ℕ) (ε : ℝ), 0 ≤ ε →
      (∀ j < n, (poissonUnitSwitchCount (j:ℝ) p:ℝ)/Real.sqrt (n:ℝ) ≤ ε) →
      ∀ t : unitInterval, |poissonInterpolatedCenteredSwitchPath n p t-
        poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p| ≤ ε := by
  filter_upwards [ae_poissonLineSwitchCountReal_sub_eq_unitCount] with p hUnit
  let F (u : ℝ) := poissonLineSwitchCountReal u p
  have hF : Monotone F := monotone_poissonLineSwitchCount_toReal p
  have h0 : F 0 = 0 := by simp [F,poissonLineSwitchCountReal,poissonLineSwitchCount]
  let L := 4/Real.pi
  let X (j : ℕ) := F ((j+1:ℕ):ℝ)-F (j:ℝ)-L
  have hX (j : ℕ) : X j = centeredPoissonUnitSwitchCount (j:ℝ) p := by
    unfold X F centeredPoissonUnitSwitchCount
    rw [hUnit]
  intro n ε hε hn t
  let u := (t:ℝ)*(n:ℝ)
  have hu : 0 ≤ u := mul_nonneg t.2.1 (Nat.cast_nonneg _)
  have hN : u ≤ n := by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg n)
  rw [poissonCenteredSwitchIncrement_eq t.2.1 (Nat.cast_nonneg _) p,zero_mul,sub_zero]
  change |unitMeshInterpolation n (fun j ↦ centeredPoissonUnitSwitchCount (j:ℝ) p) u/Real.sqrt (n:ℝ)-
    (F u-L*u)/Real.sqrt (n:ℝ)| ≤ ε
  simp_rw [← hX]
  rcases hN.eq_or_lt with he | hl
  · rw [he,show unitMeshInterpolation n X (n:ℝ) = F (n:ℝ)-L*(n:ℝ) from
      unitMeshInterpolation_centered_right h0 L,sub_self,abs_zero]
    exact hε
  · let j := ⌊u⌋₊
    have hj : j < n := by exact_mod_cast (Nat.floor_le hu).trans_lt hl
    have h := abs_unitMeshInterpolation_sub_centered_le h0 (hF.monotoneOn _) L hu hl
    change |unitMeshInterpolation n X u-(F u-L*u)| ≤ F ((j+1:ℕ):ℝ)-F (j:ℝ) at h
    rw [show F ((j+1:ℕ):ℝ)-F (j:ℝ) = (poissonUnitSwitchCount (j:ℝ) p:ℝ) from hUnit j] at h
    rw [← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)).trans (hn j hj)

theorem ae_eventually_uniform_poissonInterpolatedCenteredSwitchPath_sub_lt :
    ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ t : unitInterval,
      |poissonInterpolatedCenteredSwitchPath n p t-
        poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p| < ε := by
  filter_upwards [ae_abs_poissonInterpolatedCenteredSwitchPath_sub_le_of_unitCount_bound,
    ae_eventually_poissonUnitSwitchCount_div_sqrt_lt] with p hp hMax
  intro ε hε
  filter_upwards [hMax (ε/2) (half_pos hε)] with n hn
  exact fun t ↦ (hp n (ε/2) (half_pos hε).le (fun j hj ↦ (hn j hj).le) t).trans_lt (half_lt_self hε)

theorem ae_poissonInterpolatedCenteredSwitchPath_one_eq :
    ∀ᵐ p ∂law, ∀ n : ℕ, poissonInterpolatedCenteredSwitchPath n p 1 =
      (poissonLineSwitchCountReal (n:ℝ) p-(4/Real.pi)*(n:ℝ))/Real.sqrt (n:ℝ) := by
  filter_upwards [ae_poissonLineSwitchCountReal_sub_eq_unitCount] with p hp
  intro n
  let F (u : ℝ) := poissonLineSwitchCountReal u p
  have h0 : F 0 = 0 := by simp [F,poissonLineSwitchCountReal,poissonLineSwitchCount]
  have hUnit (j : ℕ) : F ((j+1:ℕ):ℝ)-F (j:ℝ)-4/Real.pi =
      centeredPoissonUnitSwitchCount (j:ℝ) p := by
    unfold F centeredPoissonUnitSwitchCount
    rw [hp]
  change unitMeshInterpolation n (fun j ↦ centeredPoissonUnitSwitchCount (j:ℝ) p)
    (1*(n:ℝ))/Real.sqrt (n:ℝ) = _
  simp_rw [one_mul,← hUnit]
  rw [unitMeshInterpolation_centered_right h0 (4/Real.pi)]

end NHBandPoisson.PlanarPoissonSample
