module

public import NHBandPoisson.OrderedGaussianMarkMarginals
public import NHBandPoisson.OrderedProfileCountMarkedProcess

/-! Finite tests of ordered scalar marks can be adjoined to a discrete
spectral count vector. Away from the threshold hyperplanes the tests agree
exactly along any convergent sequence. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] {k m : ℕ}

def orderedMarkThresholds (q : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ)
    (u : ℕ → EuclideanSpace ℝ I) : Fin k → Bool :=
  fun j ↦ decide (b j < u (q j) (i j))

theorem measurable_orderedMarkThresholds (q : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ) :
    Measurable (orderedMarkThresholds q i b) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_to_bool
  have hf : Measurable (fun u : ℕ → EuclideanSpace ℝ I ↦ u (q j) (i j)) :=
    (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) (i j)).measurable.comp (measurable_pi_apply (q j))
  have h : MeasurableSet {u : ℕ → EuclideanSpace ℝ I | b j < u (q j) (i j)} :=
    measurableSet_lt measurable_const hf
  convert h using 1
  ext u
  simp [orderedMarkThresholds]

theorem eventually_eq_orderedMarkThresholds_of_tendsto {u : ℕ → EuclideanSpace ℝ I}
    {U : ℕ → ℕ → EuclideanSpace ℝ I} (hU : Tendsto U atTop (𝓝 u))
    (q : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ) (hu : ∀ j, u (q j) (i j) ≠ b j) :
    ∀ᶠ n in atTop, orderedMarkThresholds q i b (U n) = orderedMarkThresholds q i b u := by
  have h j : ∀ᶠ n in atTop, orderedMarkThresholds q i b (U n) j = orderedMarkThresholds q i b u j := by
    have hc : Continuous (fun a : ℕ → EuclideanSpace ℝ I ↦ a (q j) (i j)) :=
      (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) (i j)).comp (continuous_apply (q j))
    have hji : Tendsto (fun n ↦ U n (q j) (i j)) atTop (𝓝 (u (q j) (i j))) :=
      hc.continuousAt.tendsto.comp hU
    rcases lt_or_gt_of_ne (hu j) with hlt | hgt
    · filter_upwards [hji.eventually (Iio_mem_nhds hlt)] with n hn
      simp [orderedMarkThresholds, not_lt.mpr (le_of_lt hlt), not_lt.mpr (le_of_lt (mem_Iio.mp hn))]
    · filter_upwards [hji.eventually (Ioi_mem_nhds hgt)] with n hn
      simp [orderedMarkThresholds, hgt, mem_Ioi.mp hn]
  exact (eventually_all.mpr h).mono fun _ hn ↦ funext hn

def orderedProfileCountThresholdEvent (q : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ)
    (C : Set ((Fin m → ℕ) × (Fin k → Bool))) : Set (OrderedProfileCountObservation m × (ℕ → EuclideanSpace ℝ I)) :=
  {x | (x.1.2, orderedMarkThresholds q i b x.2) ∈ C}

theorem measurableSet_orderedProfileCountThresholdEvent (q : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ)
    (C : Set ((Fin m → ℕ) × (Fin k → Bool))) : MeasurableSet (orderedProfileCountThresholdEvent q i b C) :=
  ((measurable_snd.comp measurable_fst).prodMk ((measurable_orderedMarkThresholds q i b).comp measurable_snd))
    (MeasurableSet.of_discrete : MeasurableSet C)

set_option maxHeartbeats 1800000 in
theorem tendsto_periodicCountThresholdConditionedOrderedProfileMarkPointProcessLaw
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {B : Fin m → Set ℂ} (hB : ∀ j, MeasurableSet (B j))
    {T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → EuclideanSpace ℝ I} (hT : ∀ n, Measurable (T n))
    {Q : ProbabilityMeasure (OrderedProfileCountObservation m × (ℕ → EuclideanSpace ℝ I))}
    (hQ : Q.map Prod.fst = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB))
    (hWeak : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      ((measurable_periodicOrderedProfileCountObservation (s n) (z n) hB).prodMk (hT n))) atTop (𝓝 Q))
    (q : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ)
    (hNoAtom : ∀ᵐ y ∂(Q : Measure (OrderedProfileCountObservation m × (ℕ → EuclideanSpace ℝ I))),
      ∀ j, y.2 (q j) (i j) ≠ b j)
    (C : Set ((Fin m → ℕ) × (Fin k → Bool)))
    (hPos : 0 < (Q : Measure (OrderedProfileCountObservation m × (ℕ → EuclideanSpace ℝ I))).real
      (orderedProfileCountThresholdEvent q i b C)) :
    Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n))
      ((fun x ↦ (periodicOrderedProfileCountObservation (s n) (z n) B x, T n x)) ⁻¹'
        orderedProfileCountThresholdEvent q i b C))
      atTop (𝓝 (conditionedObservationLaw (Q : Measure (OrderedProfileCountObservation m × (ℕ → EuclideanSpace ℝ I)))
        ((measurable_orderedProfileMarkPointProcess left).comp continuous_forgetOrderedProfileCounts.measurable)
        (orderedProfileCountThresholdEvent q i b C))) := by
  have hD := measurableSet_orderedProfileCountThresholdEvent q i b C
  apply tendsto_periodicConditionedOrderedProfileMarkPointProcessLaw_of_event W L hN left s z hB hT hQ hWeak
    _ (fun n ↦ ((measurable_periodicOrderedProfileCountObservation (s n) (z n) hB).prodMk (hT n)) hD)
    _ hD hPos
  filter_upwards [hNoAtom] with y hy x hx
  have hCount := hx.fst_nhds.snd_nhds.eventually
    ((isOpen_discrete ({y.1.2} : Set (Fin m → ℕ))).mem_nhds (mem_singleton _))
  have hMarks := eventually_eq_orderedMarkThresholds_of_tendsto hx.snd_nhds q i b hy
  filter_upwards [hCount, hMarks] with n hn hm
  change ((periodicOrderedProfileCountObservation (s n) (z n) B (x n)).2,
    orderedMarkThresholds q i b (T n (x n))) ∈ C ↔ (y.1.2, orderedMarkThresholds q i b y.2) ∈ C
  rw [show (periodicOrderedProfileCountObservation (s n) (z n) B (x n)).2 = y.1.2 from hn, hm]

end NHBandPoisson
