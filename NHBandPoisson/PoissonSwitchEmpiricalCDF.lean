module

public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeExtremePair
public import NHBandPoisson.UnitIntervalInverseProfile

/-! The empirical distribution of the observed switch locations is
monotone and has a measurable generalized inverse. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchEmpiricalCDF (n : ℕ) (p : State) (t : unitInterval) : unitInterval :=
  if h : 0 < poissonLineSwitchCountReal (n:ℝ) p then
    ⟨poissonLineSwitchCountReal ((t:ℝ)*(n:ℝ)) p/poissonLineSwitchCountReal (n:ℝ) p,
      div_nonneg ENNReal.toReal_nonneg h.le,
      (div_le_one₀ h).mpr (monotone_poissonLineSwitchCount_toReal p (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg n)))⟩
  else t

theorem monotone_poissonSwitchEmpiricalCDF (n : ℕ) (p : State) :
    Monotone (poissonSwitchEmpiricalCDF n p) := by
  intro s t hst
  unfold poissonSwitchEmpiricalCDF
  split_ifs with h
  · exact div_le_div_of_nonneg_right
      (monotone_poissonLineSwitchCount_toReal p
        (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg n))) h.le
  · exact hst

theorem measurable_poissonSwitchEmpiricalCDF (n : ℕ) (t : unitInterval) :
    Measurable (fun p ↦ poissonSwitchEmpiricalCDF n p t) := by
  have hCount (x : ℝ) : Measurable (poissonLineSwitchCountReal x) :=
    (measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal
  have he : (fun p ↦ (poissonSwitchEmpiricalCDF n p t:ℝ)) =
      fun p ↦ if 0 < poissonLineSwitchCountReal (n:ℝ) p then
        poissonLineSwitchCountReal ((t:ℝ)*(n:ℝ)) p/poissonLineSwitchCountReal (n:ℝ) p else (t:ℝ) := by
    funext p
    unfold poissonSwitchEmpiricalCDF
    split_ifs <;> rfl
  have hR : Measurable (fun p ↦ (poissonSwitchEmpiricalCDF n p t:ℝ)) := by
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const (hCount (n:ℝ)))
      ((hCount ((t:ℝ)*(n:ℝ))).div (hCount (n:ℝ))) measurable_const
  exact hR.subtype_mk

@[simp] theorem poissonSwitchEmpiricalCDF_zero (n : ℕ) (p : State) :
    poissonSwitchEmpiricalCDF n p 0 = 0 := by
  apply Subtype.ext
  unfold poissonSwitchEmpiricalCDF
  split_ifs
  · change poissonLineSwitchCountReal (0*(n:ℝ)) p/poissonLineSwitchCountReal (n:ℝ) p = 0
    simp [poissonLineSwitchCountReal,poissonLineSwitchCount]
  · rfl

@[simp] theorem poissonSwitchEmpiricalCDF_one (n : ℕ) (p : State) :
    poissonSwitchEmpiricalCDF n p 1 = 1 := by
  apply Subtype.ext
  unfold poissonSwitchEmpiricalCDF
  split_ifs with h
  · change poissonLineSwitchCountReal (1*(n:ℝ)) p/poissonLineSwitchCountReal (n:ℝ) p = 1
    rw [one_mul,div_self h.ne']
  · rfl

theorem poissonSwitchEmpiricalCDF_discrepancy_eq (n : ℕ) (p : State) (t : unitInterval) :
    Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)*((poissonSwitchEmpiricalCDF n p t:ℝ)-(t:ℝ)) =
      poissonCountNormalizedRawSwitchBridgeProfile n p t := by
  by_cases h : 0 < poissonLineSwitchCountReal (n:ℝ) p
  · have hn : 0 < n := by
      by_contra! hn
      have hz : n = 0 := le_antisymm hn (Nat.zero_le _)
      simp [hz,poissonLineSwitchCountReal,poissonLineSwitchCount] at h
    rw [poissonCountNormalizedRawSwitchBridgeProfile_eq p t hn h]
    unfold poissonSwitchEmpiricalCDF
    rw [dite_eq_left h]
  · have he : poissonLineSwitchCountReal (n:ℝ) p = 0 :=
      le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg
    rw [poissonCountNormalizedRawSwitchBridgeProfile,poissonSwitchCountRealRate,he,
      zero_div,Real.sqrt_zero,inv_zero,zero_mul,zero_mul]

def poissonSwitchEmpiricalQuantile (n : ℕ) (p : State) (u : unitInterval) : unitInterval :=
  unitIntervalGeneralizedInverse (poissonSwitchEmpiricalCDF n p) u

theorem measurable_poissonSwitchEmpiricalQuantile (n : ℕ) (u : unitInterval) :
    Measurable (fun p ↦ poissonSwitchEmpiricalQuantile n p u) :=
  measurable_unitIntervalGeneralizedInverse_of_dyadic_eval (monotone_poissonSwitchEmpiricalCDF n)
    (fun m i ↦ measurable_poissonSwitchEmpiricalCDF n (unitDyadicGrid m i)) u

def poissonCountNormalizedSwitchQuantileDiscrepancy (n : ℕ) (p : State) (u : unitInterval) : ℝ :=
  Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)*((poissonSwitchEmpiricalQuantile n p u:ℝ)-(u:ℝ))

theorem measurable_poissonCountNormalizedSwitchQuantileDiscrepancy (n : ℕ) (u : unitInterval) :
    Measurable (fun p ↦ poissonCountNormalizedSwitchQuantileDiscrepancy n p u) :=
  (Real.continuous_sqrt.measurable.comp
    (measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal).mul
    ((measurable_subtype_coe.comp (measurable_poissonSwitchEmpiricalQuantile n u)).sub_const _)

end NHBandPoisson.PlanarPoissonSample
