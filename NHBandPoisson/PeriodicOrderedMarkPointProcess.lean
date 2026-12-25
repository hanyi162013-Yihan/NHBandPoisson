module

public import NHBandPoisson.PeriodicAnchorDirectionPointProcess

/-! In the periodic model, an ordered mark readout can use the entire
eigenline while preserving the passage to vague convergence. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {W L : ℕ} {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [T1Space Y]

def finitePeriodicOrderedMarkPointProcess [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : Bool) (s : ℝ) (z : ℂ) (T : FullAnchorInput W L → ℕ → Y)
    (p : FullAnchorInput W L) : AnchorDirectionPointProcess Y :=
  finite (FiniteBorelObservation.ofAtoms (Finset.range (Fintype.card (Site W L)))
    (anchorDirectionPoints left (periodicSampledAnchorProfileJointObservation s z p, T p)))

theorem measurable_finitePeriodicOrderedMarkPointProcess [NeZero L] [NeZero (Fintype.card (Site W L))]
    [SecondCountableTopology Y] (left : Bool) (s : ℝ) (z : ℂ) {T : FullAnchorInput W L → ℕ → Y}
    (hT : Measurable T) :
    Measurable (finitePeriodicOrderedMarkPointProcess left s z T) :=
  (continuous_finite_ofAtoms _).measurable.comp ((continuous_anchorDirectionPoints left).measurable.comp
    ((measurable_periodicSampledAnchorProfileJointObservation s z).prodMk hT))

theorem tendsto_finitePeriodicOrderedMarkPointProcess_of_orderedConvergence
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ) (T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → Y)
    (p : ∀ n, FullAnchorInput (W n) (L n)) (x : MarkedPoissonSample.State × (ℕ → Y))
    (hEscape : escapesSpectralBalls anchorDirectionSpectrum
      (anchorDirectionPoints left (poissonOrderedAnchorDirectionObservation x)))
    (hOrdered : Tendsto (fun n ↦ (periodicSampledAnchorProfileJointObservation (s n) (z n) (p n), T n (p n)))
      atTop (𝓝 (poissonOrderedAnchorDirectionObservation x))) :
    Tendsto (fun n ↦ finitePeriodicOrderedMarkPointProcess left (s n) (z n) (T n) (p n))
      atTop (𝓝 (poissonAnchorDirectionPointProcess left x)) := by
  apply tendsto_finiteOrderedAtoms_of_orderedConvergence continuous_anchorDirectionSpectrum hEscape _ _
    (show Tendsto (fun n ↦ Fintype.card (Site (W n) (L n))) atTop atTop by simpa only [card_site] using hN)
    _ ((continuous_anchorDirectionPoints (Y := Y) left).continuousAt.tendsto.comp hOrdered)
  intro n j k hjk hk
  have hj := hjk.trans_lt hk
  change ‖(periodicNearestMarkedPoint false left (s n) (z n) (p n).1
    (rankIndexWithFallback _ j).val).1‖ ≤
    ‖(periodicNearestMarkedPoint false left (s n) (z n) (p n).1
    (rankIndexWithFallback _ k).val).1‖
  exact monotone_periodicNearestMarkedPoint_norm left (s n) (z n) (p n).1
    (show (rankIndexWithFallback _ j).val ≤ (rankIndexWithFallback _ k).val by
      rw [rankIndexWithFallback_val_eq hj, rankIndexWithFallback_val_eq hk]
      exact hjk)

set_option maxHeartbeats 1500000 in
theorem tendsto_periodicOrderedMarkPointProcessLaw
    [PseudoMetrizableSpace Y] [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → Y} (hT : ∀ n, Measurable (T n))
    (Q : ProbabilityMeasure Y)
    (hOrdered : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        ((measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)).prodMk (hT n))) atTop
      (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
        (iidOrderedAnchorDirectionLaw Q)))) :
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n)))
      atTop (𝓝 (observationLaw (MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)))
        (measurable_poissonAnchorDirectionPointProcess left))) := by
  let A n (p : FullAnchorInput (W n) (L n)) := (periodicSampledAnchorProfileJointObservation (s n) (z n) p, T n p)
  let Z := poissonOrderedAnchorDirectionObservation (Y := Y)
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))
  have hA n : Measurable (A n) :=
    (measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)).prodMk (hT n)
  have hZ : Measurable Z := measurable_poissonOrderedAnchorDirectionObservation
  rw [← poissonOrderedAnchorDirectionObservation_law Q] at hOrdered
  obtain ⟨P, hTarget, hFull, hAS⟩ :=
    exists_fullSequenceObservationCoupling_of_pseudometrizable μ ν A hA Z hZ hOrdered
  let S := ((MarkedPoissonSample.State × (ℕ → Y)) × ℝ) × (∀ n, FullAnchorInput (W n) (L n))
  let τ (p : S) := p.1.1
  let π n (p : S) := p.2 n
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  apply tendsto_observationLaw_of_measurePreserving_coupling P μ ν hπ hτ
    (fun n ↦ measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n))
    (measurable_poissonAnchorDirectionPointProcess left)
  filter_upwards [hAS, hτ.quasiMeasurePreserving.ae (ae_escapes_poissonAnchorDirectionPoints left Q)] with p hp he
  exact tendsto_finitePeriodicOrderedMarkPointProcess_of_orderedConvergence W L hN left s z T (π · p) (τ p) he hp

end NHBandPoisson
