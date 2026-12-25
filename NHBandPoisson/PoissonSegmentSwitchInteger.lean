module

public import NHBandPoisson.PoissonSegmentSwitchIntensity
public import NHBandPoisson.ObservationCouplingConditionedLabels
public import Mathlib.MeasureTheory.Function.Floor

/-! The increasing integer counts stabilize almost surely. This
gives a countable output law and uniform convergence over all its events. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def segmentNearestSwitchInteger (a b : ℂ) (p : State) : ℕ :=
  ⌊(segmentNearestSwitchCount a b p).toReal⌋₊

theorem measurable_segmentNearestSwitchInteger (a b : ℂ) : Measurable (segmentNearestSwitchInteger a b) :=
  Nat.measurable_floor.comp (measurable_segmentNearestSwitchCount a b).ennreal_toReal

theorem ae_eventually_eq_segmentNearestSwitchInteger (a b : ℂ) :
    ∀ᵐ p ∂law, ∀ᶠ n in atTop, dyadicNearestSwitchCount a b n p = segmentNearestSwitchInteger a b p := by
  filter_upwards [ae_segmentNearestSwitchCount_lt_top a b] with p hp
  let c (n : ℕ) := dyadicNearestSwitchCount a b n p
  let d := segmentNearestSwitchCount a b p
  have hSup : ∀ n : ℕ, (c n : ℝ≥0∞) ≤ d := fun n ↦ le_iSup (fun j ↦ (c j : ℝ≥0∞)) n
  obtain ⟨N, hN⟩ := exists_nat_gt d.toReal
  have hBdd : BddAbove (range c) := by
    refine ⟨N, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hc : (c n : ℝ) ≤ d.toReal := by
      simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hp.ne (hSup n)
    exact_mod_cast hc.trans hN.le
  let M := sSup (range c)
  obtain ⟨j, hj⟩ : M ∈ range c := Nat.sSup_mem (range_nonempty c) hBdd
  have hUpper (n : ℕ) : c n ≤ M := le_csSup hBdd (mem_range_self n)
  have hD : d = (M : ℝ≥0∞) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      exact_mod_cast hUpper n
    · rw [← hj]
      exact hSup j
  have hInt : segmentNearestSwitchInteger a b p = M := by
    change ⌊d.toReal⌋₊ = M
    rw [hD, ENNReal.toReal_natCast, Nat.floor_natCast]
  rw [hInt]
  refine eventually_atTop.mpr ⟨j, fun n hn ↦ ?_⟩
  exact le_antisymm (hUpper n) (hj ▸ monotone_dyadicNearestSwitchCount a b p hn)

theorem ae_coe_segmentNearestSwitchInteger (a b : ℂ) :
    ∀ᵐ p ∂law, (segmentNearestSwitchInteger a b p : ℝ≥0∞) = segmentNearestSwitchCount a b p := by
  filter_upwards [ae_eventually_eq_segmentNearestSwitchInteger a b] with p h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hBound (n : ℕ) : dyadicNearestSwitchCount a b n p ≤ segmentNearestSwitchInteger a b p := by
    rw [← hN (max n N) (le_max_right _ _)]
    exact monotone_dyadicNearestSwitchCount a b p (le_max_left _ _)
  change (segmentNearestSwitchInteger a b p : ℝ≥0∞) =
    ⨆ n, (dyadicNearestSwitchCount a b n p : ℝ≥0∞)
  apply le_antisymm
  · rw [← hN N le_rfl]
    exact le_iSup (fun n ↦ (dyadicNearestSwitchCount a b n p : ℝ≥0∞)) N
  · exact iSup_le fun n ↦ by exact_mod_cast hBound n

theorem tendstoUniformly_dyadicNearestSwitchCountLaw (a b : ℂ) :
    TendstoUniformly (fun n S ↦ (law.map (dyadicNearestSwitchCount a b n)).real S)
      (fun S ↦ (law.map (segmentNearestSwitchInteger a b)).real S) atTop :=
  tendstoUniformly_labelLaw_of_ae_eventually_eq law (fun _ ↦ law) law (fun _ ↦ MeasurePreserving.id law)
    (MeasurePreserving.id law) (measurable_dyadicNearestSwitchCount a b) (measurable_segmentNearestSwitchInteger a b)
    (ae_eventually_eq_segmentNearestSwitchInteger a b)

theorem integral_segmentNearestSwitchInteger (a b : ℂ) :
    (∫ p, (segmentNearestSwitchInteger a b p : ℝ) ∂law) = (4/Real.pi)*dist a b := by
  have hMeas : Measurable (fun p ↦ (segmentNearestSwitchInteger a b p : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_segmentNearestSwitchInteger a b)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hMeas.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [lintegral_congr_ae (ae_coe_segmentNearestSwitchInteger a b), lintegral_segmentNearestSwitchCount,
    ENNReal.toReal_ofReal (by positivity)]

end NHBandPoisson.PlanarPoissonSample
