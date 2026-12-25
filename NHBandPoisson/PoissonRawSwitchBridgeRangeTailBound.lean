module

public import NHBandPoisson.UnitDyadicPathNormTail
public import NHBandPoisson.PoissonUnitSwitchScaledTail
public import NHBandPoisson.SwitchBridgeRangeLimit

/-! The raw switch range has a uniformly bounded inverse-fourth tail.
The interpolated path and the unit-window approximation error supply
the two contributions to that bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem exists_measureReal_poissonInterpolatedCenteredSwitchPath_norm_gt_le :
    ∃ K ≥ (0:ℝ), ∀ (n : ℕ) (x : ℝ), 0 < x →
      law.real {p | x < ‖poissonInterpolatedCenteredSwitchPath n p‖} ≤ K/x^4 := by
  obtain ⟨B,hB,hZero,hStep⟩ := exists_fourth_bound_poissonInterpolatedCenteredSwitchPathLaws
  obtain ⟨K,hK,h⟩ := exists_measureReal_norm_gt_le_of_fourth_bound
    poissonInterpolatedCenteredSwitchPathLaw hB.le hZero hStep
  refine ⟨K,hK,fun n x hx ↦ ?_⟩
  have hh := h n x hx
  have hM : MeasurableSet {f : C(unitInterval, ℝ) | x < ‖f‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  change (law.map (poissonInterpolatedCenteredSwitchPath n)).real {f : C(unitInterval, ℝ) | x < ‖f‖} ≤ _ at hh
  rw [measureReal_def,Measure.map_apply (measurable_poissonInterpolatedCenteredSwitchPath n) hM] at hh
  exact hh

private theorem poissonRawSwitchBridgeRange_le_of_profile_bound {n : ℕ} {p : State} {x : ℝ}
    (h : ∀ t : unitInterval, |poissonRawSwitchBridgeProfile n p t| ≤ x) :
    poissonRawSwitchBridgeRange n p ≤ 2*x := by
  rw [poissonRawSwitchBridgeRange,poissonRawSwitchBridgeExtremePair_eq_csSup]
  have hU : sSup (range fun t ↦ poissonRawSwitchBridgeProfile n p t) ≤ x :=
    csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact (le_abs_self _).trans (h t))
  have hD : sSup (range fun t ↦ -poissonRawSwitchBridgeProfile n p t) ≤ x :=
    csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact (neg_le_abs _).trans (h t))
  linarith

set_option maxHeartbeats 7000000 in
theorem exists_measureReal_poissonRawSwitchBridgeRange_gt_le :
    ∃ K ≥ (0:ℝ), ∀ (n : ℕ) (x : ℝ), 0 < x →
      law.real {p | x < poissonRawSwitchBridgeRange n p} ≤ K/x^4 := by
  obtain ⟨A,hA,hPath⟩ := exists_measureReal_poissonInterpolatedCenteredSwitchPath_norm_gt_le
  obtain ⟨B,hB,hUnit⟩ := exists_measureReal_poissonUnitSwitchCount_div_sqrt_gt_le
  refine ⟨(8:ℝ)^4*(A+B),by positivity,fun n x hx ↦ ?_⟩
  let ε := x/8
  have hε : 0 < ε := by unfold ε; positivity
  let P := poissonInterpolatedCenteredSwitchPath n
  let E : Set State := {p | ε < ‖P p‖}
  let F : Set State := {p | ∃ j < n, ε < (poissonUnitSwitchCount (j:ℝ) p:ℝ)/Real.sqrt (n:ℝ)}
  have hSub : {p | x < poissonRawSwitchBridgeRange n p} ≤ᵐ[law] E ∪ F := by
    filter_upwards [ae_abs_poissonInterpolatedCenteredSwitchPath_sub_le_of_unitCount_bound] with p hp
    intro hBad
    by_contra! hGood
    have hP : ‖P p‖ ≤ ε := le_of_not_gt fun h ↦ hGood (Or.inl h)
    have hF (j : ℕ) (hj : j < n) :
        (poissonUnitSwitchCount (j:ℝ) p:ℝ)/Real.sqrt (n:ℝ) ≤ ε :=
      le_of_not_gt fun h ↦ hGood (Or.inr ⟨j,hj,h⟩)
    let g (t : unitInterval) := poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p
    have hG (t : unitInterval) : |g t| ≤ 2*ε := by
      have h := hp n ε hε.le hF t
      change |P p t-g t| ≤ ε at h
      calc
        |g t| = |(g t-P p t)+P p t| := by rw [sub_add_cancel]
        _ ≤ |g t-P p t|+|P p t| := abs_add_le _ _
        _ ≤ ε+ε := by
          rw [abs_sub_comm (g t) (P p t)]
          exact add_le_add h ((ContinuousMap.norm_coe_le_norm (P p) t).trans hP)
        _ = _ := by ring
    have hB (t : unitInterval) : |poissonRawSwitchBridgeProfile n p t| ≤ 2*(2*ε) := by
      have h := abs_unitIntervalBridgeProfile_sub_le (f:=g) (g:=fun _ ↦ 0)
        (fun u ↦ by simpa only [sub_zero] using hG u) t
      change |unitIntervalBridgeProfile g t| ≤ _
      simpa only [unitIntervalBridgeProfile,mul_zero,sub_zero] using h
    have hL := poissonRawSwitchBridgeRange_le_of_profile_bound hB
    have hX : 2*(2*(2*ε)) = x := by unfold ε; ring
    exact (show x < poissonRawSwitchBridgeRange n p from hBad).not_ge (hL.trans_eq hX)
  have hE : law.real E ≤ A/ε^4 := hPath n ε hε
  have hF : law.real F ≤ B/ε^4 := hUnit n ε hε
  calc
    _ ≤ law.real (E ∪ F) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
    _ ≤ law.real E+law.real F := measureReal_union_le E F
    _ ≤ A/ε^4+B/ε^4 := add_le_add hE hF
    _ = _ := by unfold ε; ring

end NHBandPoisson.PlanarPoissonSample
