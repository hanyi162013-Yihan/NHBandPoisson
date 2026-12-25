module

public import NHBandPoisson.OrderedProfileWindowMembershipLimit
public import NHBandPoisson.OrderedProfileMarkPointProcess
public import NHBandPoisson.LocallyFiniteOrderedBorelCounts
public import NHBandPoisson.LocallyFiniteVagueBorelMass

/-! Once the ordered geometry retains Borel spectral membership,
continuity sets of the marks give exact bounded rectangle counts. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Classical ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T1Space Y]

def anchorMarkedRectangle (B : Set ℂ) (U : Set Y) : Set (AnchorDirectionPoint Y) :=
  {x | anchorDirectionSpectrum x ∈ B ∧ x.2 ∈ U}

theorem measurableSet_anchorMarkedRectangle {B : Set ℂ} (hB : MeasurableSet B) {U : Set Y} (hU : MeasurableSet U) :
    MeasurableSet (anchorMarkedRectangle B U) :=
  ((measurable_fst.comp (measurable_fst.comp measurable_fst)) hB).inter (measurable_snd hU)

def anchorMarkedRectangleCount (B : Set ℂ) (U : Set Y) (x : AnchorDirectionPointProcess Y) : ℕ :=
  ⌊x.measure.real (anchorMarkedRectangle B U)⌋₊

theorem measurable_anchorMarkedRectangleCount [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
    [PseudoMetrizableSpace Y] {B : Set ℂ} (hB : MeasurableSet B) {U : Set Y} (hU : MeasurableSet U) :
    Measurable (anchorMarkedRectangleCount B U) :=
  (measurable_borelMass (measurableSet_anchorMarkedRectangle hB hU)).ennreal_toReal.nat_floor

def forgetOrderedWindowMembership (x : OrderedProfileWindowObservation × (ℕ → Y)) : OrderedSampledAnchorProfiles × (ℕ → Y) :=
  (x.1.1, x.2)

theorem continuous_forgetOrderedWindowMembership : Continuous (forgetOrderedWindowMembership (Y := Y)) :=
  (continuous_fst.comp continuous_fst).prodMk continuous_snd

set_option maxHeartbeats 2100000 in
theorem eventually_anchorMarkedRectangleCount_eq_of_orderedConvergence
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → Y) (p : ∀ n, FullAnchorInput (W n) (L n))
    (y : OrderedProfileWindowObservation × (ℕ → Y)) (B : ℕ → Set ℂ) (i : ℕ)
    (hB : MeasurableSet (B i)) (hBb : Bornology.IsBounded (B i)) {U : Set Y} (hU : MeasurableSet U)
    (hConsistent : ∀ q, y.1.2 q i = decide (orderedProfileSpectrum left y.1.1 q ∈ B i))
    (hNoBoundary : ∀ q, y.2 q ∉ frontier U)
    (hEscape : escapesSpectralBalls anchorDirectionSpectrum (orderedProfileMarkPoints left (forgetOrderedWindowMembership y)))
    (hOrdered : Tendsto (fun n ↦ (orderedProfileWindowObservation left B (orderedFullSampledAnchorProfiles (s n) (z n) (p n)), T n (p n)))
      atTop (𝓝 y)) :
    ∀ᶠ n in atTop,
      anchorMarkedRectangleCount (B i) U (finitePeriodicOrderedMarkPointProcess left (s n) (z n) (T n) (p n)) =
        anchorMarkedRectangleCount (B i) U (orderedProfileMarkPointProcess left (forgetOrderedWindowMembership y)) := by
  let x n := anchorDirectionPoints left (periodicSampledAnchorProfileJointObservation (s n) (z n) (p n), T n (p n))
  let a := orderedProfileMarkPoints left (forgetOrderedWindowMembership y)
  have hT : Tendsto x atTop (𝓝 a) :=
    ((continuous_orderedProfileMarkPoints (Y := Y) left).comp continuous_forgetOrderedWindowMembership).continuousAt.tendsto.comp hOrdered
  obtain ⟨R, _, hR⟩ := hBb.subset_ball_lt 0 (0 : ℂ)
  obtain ⟨r, hr⟩ := exists_nat_gt R
  have hBound : ∀ x ∈ anchorMarkedRectangle (B i) U, ‖anchorDirectionSpectrum x‖ ≤ (r : ℝ) := by
    intro x hx
    have h := hR hx.1
    rw [mem_ball, dist_zero_right] at h
    exact h.le.trans hr.le
  have hCard : Tendsto (fun n ↦ Fintype.card (Site (W n) (L n))) atTop atTop := by
    simpa only [card_site] using hN
  have hMono n j k (hjk : j ≤ k) (hk : k < Fintype.card (Site (W n) (L n))) :
      ‖anchorDirectionSpectrum (x n j)‖ ≤ ‖anchorDirectionSpectrum (x n k)‖ := by
    have hj := hjk.trans_lt hk
    change ‖(periodicNearestMarkedPoint false left (s n) (z n) (p n).1 (rankIndexWithFallback _ j).val).1‖ ≤
      ‖(periodicNearestMarkedPoint false left (s n) (z n) (p n).1 (rankIndexWithFallback _ k).val).1‖
    exact monotone_periodicNearestMarkedPoint_norm left (s n) (z n) (p n).1
      (show (rankIndexWithFallback _ j).val ≤ (rankIndexWithFallback _ k).val by
        rw [rankIndexWithFallback_val_eq hj, rankIndexWithFallback_val_eq hk]
        exact hjk)
  have hMem q : ∀ᶠ n in atTop, (x n q ∈ anchorMarkedRectangle (B i) U ↔ a q ∈ anchorMarkedRectangle (B i) U) := by
    have hBStable := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hOrdered.fst_nhds.snd_nhds q) i
    have hTests := hBStable.eventually ((isOpen_discrete ({y.1.2 q i} : Set Bool)).mem_nhds (mem_singleton _))
    have hUStable := eventually_mem_iff_of_tendsto_of_notMem_frontier (tendsto_pi_nhds.mp hOrdered.snd_nhds q) (hNoBoundary q)
    filter_upwards [hTests, hUStable] with n hn hu
    have hEq : decide (anchorDirectionSpectrum (x n q) ∈ B i) = decide (anchorDirectionSpectrum (a q) ∈ B i) :=
      (show decide (anchorDirectionSpectrum (x n q) ∈ B i) = y.1.2 q i from hn).trans (hConsistent q)
    exact and_congr (by simpa only [decide_eq_decide] using hEq) hu
  have hCount := eventually_measure_finiteOrderedAtoms_eq_of_membership continuous_anchorDirectionSpectrum hEscape x _
    hCard hMono hT (measurableSet_anchorMarkedRectangle hB hU) r hBound hMem
  exact hCount.mono fun n hn ↦ congrArg (fun v : ℝ≥0∞ ↦ ⌊v.toReal⌋₊) hn

end NHBandPoisson
