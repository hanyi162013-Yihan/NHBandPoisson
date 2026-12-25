module

public import NHBandPoisson.AlmostSureObservationLawComparison
public import NHBandPoisson.DyadicLowerIntervalCounts
public import NHBandPoisson.PoissonRawSwitchProfileApproximation
public import NHBandPoisson.PoissonSwitchFunctionalGaussianLimit
public import NHBandPoisson.UnitDyadicSupNorm

/-! The maximum absolute centered count has the Brownian supremum
limit for the actual count profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonRawCenteredSwitchMaximum (n : ℕ) (p : State) : ℝ :=
  unitDyadicAbsSup (fun t ↦ poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p)

theorem measurable_poissonRawCenteredSwitchMaximum (n : ℕ) :
    Measurable (poissonRawCenteredSwitchMaximum n) :=
  measurable_unitDyadicAbsSup (fun _ _ ↦ measurable_poissonCenteredSwitchIncrement _ _ _)

theorem exists_abs_poissonRawCenteredSwitchProfile_bound (n : ℕ) (p : State) :
    ∃ M : ℝ, ∀ t : unitInterval, |poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p| ≤ M := by
  let L := 4/Real.pi
  have hL : 0 ≤ L := by unfold L; positivity
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨(poissonLineSwitchCountReal (n:ℝ) p+L*n)/Real.sqrt (n:ℝ),fun t ↦ ?_⟩
  let u := (t:ℝ)*(n:ℝ)
  have hu : 0 ≤ u := mul_nonneg t.2.1 hn
  have hU : u ≤ n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 hn
  have hCount : poissonLineSwitchCountReal u p ≤ poissonLineSwitchCountReal (n:ℝ) p :=
    monotone_poissonLineSwitchCount_toReal p hU
  have hCount₀ : 0 ≤ poissonLineSwitchCountReal u p := ENNReal.toReal_nonneg
  have hBound : |poissonLineSwitchCountReal u p-L*u| ≤ poissonLineSwitchCountReal (n:ℝ) p+L*n :=
    abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hU hL],by linarith [mul_nonneg hL hu,mul_nonneg hL hn]⟩
  rw [poissonCenteredSwitchIncrement_eq t.2.1 hn p,zero_mul,sub_zero,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hBound (Real.sqrt_nonneg _)

theorem tendsto_poissonRawCenteredSwitchProfile_dyadicLower (n : ℕ) (p : State) (t : unitInterval) :
    Tendsto (fun m : ℕ ↦ poissonCenteredSwitchIncrement 0 (unitDyadicLower m t:ℝ) (n:ℝ) p)
      atTop (𝓝 (poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p)) := by
  let M := (poissonLineSwitchObservation p).measure
  let L := 4/Real.pi
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hFin : M (Ioo 0 ((t:ℝ)*(n:ℝ))) ≠ ∞ :=
    ((measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top)).ne
  have hC : Tendsto (fun m : ℕ ↦ poissonSwitchCountRealBetween 0 ((unitDyadicLower m t:ℝ)*(n:ℝ)) p)
      atTop (𝓝 (poissonSwitchCountRealBetween 0 ((t:ℝ)*(n:ℝ)) p)) :=
    tendsto_measureReal_Ioo_unitDyadicLower_mul M t hn hFin
  have h := (hC.sub ((tendsto_unitDyadicLower_mul t (n:ℝ)).const_mul L)).div_const (Real.sqrt (n:ℝ))
  have he (s : unitInterval) : poissonCenteredSwitchIncrement 0 (s:ℝ) (n:ℝ) p =
      (poissonSwitchCountRealBetween 0 ((s:ℝ)*(n:ℝ)) p-L*((s:ℝ)*(n:ℝ)))/Real.sqrt (n:ℝ) := by
    rw [poissonCenteredSwitchIncrement_eq s.2.1 hn p,zero_mul,sub_zero]
  simp_rw [he]
  exact h

theorem poissonRawCenteredSwitchMaximum_eq_csSup (n : ℕ) (p : State) :
    poissonRawCenteredSwitchMaximum n p =
      sSup (range fun t : unitInterval ↦ |poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p|) :=
  unitDyadicAbsSup_eq_csSup (exists_abs_poissonRawCenteredSwitchProfile_bound n p)
    (tendsto_poissonRawCenteredSwitchProfile_dyadicLower n p)

def poissonSwitchBrownianSupremumLaw : ProbabilityMeasure ℝ :=
  poissonSwitchBrownianPathLaw.map (fun f : C(unitInterval, ℝ) ↦ ‖f‖)

theorem tendsto_poissonRawCenteredSwitchMaximumLaw :
    Tendsto (fun n : ℕ ↦ observationLaw law (measurable_poissonRawCenteredSwitchMaximum n))
      atTop (𝓝 poissonSwitchBrownianSupremumLaw) := by
  let F (n : ℕ) (p : State) := ‖poissonInterpolatedCenteredSwitchPath n p‖
  have hF n : Measurable (F n) := continuous_norm.measurable.comp (measurable_poissonInterpolatedCenteredSwitchPath n)
  have hL : Tendsto (fun n ↦ observationLaw law (hF n)) atTop (𝓝 poissonSwitchBrownianSupremumLaw) := by
    have h := (ProbabilityMeasure.continuous_map continuous_norm).continuousAt.tendsto.comp
      tendsto_poissonInterpolatedCenteredSwitchPathLaw
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (law.map (poissonInterpolatedCenteredSwitchPath n)).map norm = law.map (F n)
    rw [Measure.map_map continuous_norm.measurable (measurable_poissonInterpolatedCenteredSwitchPath n)]
    rfl
  refine tendsto_observationLaw_of_ae_eventually_dist_lt law hF measurable_poissonRawCenteredSwitchMaximum ?_ hL
  filter_upwards [ae_eventually_uniform_poissonInterpolatedCenteredSwitchPath_sub_lt] with p hp
  intro ε hε
  filter_upwards [hp (ε/2) (half_pos hε)] with n hn
  rw [dist_comm,Real.dist_eq]
  exact (abs_unitDyadicAbsSup_sub_norm_le (half_pos hε).le
    (fun t ↦ by rw [abs_sub_comm]; exact (hn t).le)).trans_lt (half_lt_self hε)

end NHBandPoisson.PlanarPoissonSample
