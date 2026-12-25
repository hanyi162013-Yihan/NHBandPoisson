module

public import NHBandPoisson.PeriodicOrderedAnchorDirectionLimits
public import NHBandPoisson.LocallyFiniteVagueOrderedAtoms
public import NHBandPoisson.WeakObservationAlmostSureCoupling
public import NHBandPoisson.ObservationLawFromCoupling

/-! Independently marked Poisson convergence for the eigenvalue, sampled
anchor, centered block mass profile, and within-anchor direction marks. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {W L : ℕ} {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]

abbrev AnchorDirectionPoint (Y : Type*) := ((ℂ × ℝ) × CircleBlockProfileMark) × Y

abbrev AnchorDirectionPointProcess (Y : Type*) [TopologicalSpace Y] [MeasurableSpace Y] :=
  LocallyFiniteBorelObservation (AnchorDirectionPoint Y)

def anchorDirectionSpectrum (p : AnchorDirectionPoint Y) : ℂ := p.1.1.1

theorem continuous_anchorDirectionSpectrum : Continuous (anchorDirectionSpectrum (Y := Y)) :=
  continuous_fst.comp (continuous_fst.comp continuous_fst)

def anchorDirectionPoints (left : Bool) (p : SampledAnchorProfileJointObservation × (ℕ → Y)) :
    ℕ → AnchorDirectionPoint Y :=
  fun q ↦ (p.1.1 q left, p.2 q)

theorem continuous_anchorDirectionPoints (left : Bool) :
    Continuous (anchorDirectionPoints (Y := Y) left) :=
  continuous_pi fun q ↦ ((continuous_apply left).comp ((continuous_apply q).comp
    (continuous_fst.comp continuous_fst))).prodMk ((continuous_apply q).comp continuous_snd)

def periodicOrderedAnchorDirectionObservation [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : Bool) (s : ℝ) (z : ℂ) (D : (Fin W → ℝ) → Y) (p : FullAnchorInput W L) :
    SampledAnchorProfileJointObservation × (ℕ → Y) :=
  (periodicSampledAnchorProfileJointObservation s z p, fun q ↦ D (fullOrderedAnchorShares (fun _ ↦ left) s z p q))

theorem measurable_periodicOrderedAnchorDirectionObservation [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : Bool) (s : ℝ) (z : ℂ) {D : (Fin W → ℝ) → Y} (hD : Measurable D) :
    Measurable (periodicOrderedAnchorDirectionObservation (L := L) left s z D) :=
  (measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
    (Measurable.of_eval fun q ↦ hD.comp ((measurable_pi_apply q).comp (measurable_fullOrderedAnchorShares (W := W) (L := L) (fun _ ↦ left) s z)))

def poissonOrderedAnchorDirectionObservation (p : MarkedPoissonSample.State × (ℕ → Y)) :
    SampledAnchorProfileJointObservation × (ℕ → Y) :=
  (poissonSampledAnchorProfileJointObservation p.1, p.2)

theorem measurable_poissonOrderedAnchorDirectionObservation :
    Measurable (poissonOrderedAnchorDirectionObservation (Y := Y)) :=
  measurable_poissonSampledAnchorProfileJointObservation.prodMap measurable_id

theorem poissonOrderedAnchorDirectionObservation_law (Q : ProbabilityMeasure Y) :
    observationLaw (MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)))
      measurable_poissonOrderedAnchorDirectionObservation =
      (observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
        (iidOrderedAnchorDirectionLaw Q) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))).map
    (Prod.map poissonSampledAnchorProfileJointObservation id) = _
  rw [← Measure.map_prod_map _ _ measurable_poissonSampledAnchorProfileJointObservation measurable_id, Measure.map_id]
  rfl

variable [T1Space Y]

def periodicAnchorDirectionPointProcess [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : Bool) (s : ℝ) (z : ℂ) (D : (Fin W → ℝ) → Y) (p : FullAnchorInput W L) :
    AnchorDirectionPointProcess Y :=
  finite (FiniteBorelObservation.ofAtoms (Finset.range (Fintype.card (Site W L)))
    (anchorDirectionPoints left (periodicOrderedAnchorDirectionObservation left s z D p)))

theorem measurable_periodicAnchorDirectionPointProcess [NeZero L] [NeZero (Fintype.card (Site W L))]
    [SecondCountableTopology Y] (left : Bool) (s : ℝ) (z : ℂ) {D : (Fin W → ℝ) → Y} (hD : Measurable D) :
    Measurable (periodicAnchorDirectionPointProcess (L := L) left s z D) :=
  (continuous_finite_ofAtoms _).measurable.comp ((continuous_anchorDirectionPoints left).measurable.comp
    (measurable_periodicOrderedAnchorDirectionObservation left s z hD))

def poissonAnchorDirectionPointProcess (left : Bool) (p : MarkedPoissonSample.State × (ℕ → Y)) :
    AnchorDirectionPointProcess Y :=
  orderedAtomObservation continuous_anchorDirectionSpectrum
    (anchorDirectionPoints left (poissonOrderedAnchorDirectionObservation p))

theorem measurable_poissonAnchorDirectionPointProcess [RegularSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] (left : Bool) :
    Measurable (poissonAnchorDirectionPointProcess (Y := Y) left) :=
  (measurable_orderedAtomObservation continuous_anchorDirectionSpectrum).comp
    ((continuous_anchorDirectionPoints left).measurable.comp measurable_poissonOrderedAnchorDirectionObservation)

theorem ae_escapes_nearestMarkedSpectra :
    ∀ᵐ x ∂MarkedPoissonSample.law, ∀ r : ℕ, ∃ N : ℕ,
      ∀ j ≥ N, (r : ℝ) < ‖(MarkedPoissonSample.nearestMarkedPoint x j).1‖ := by
  have hσ := MarkedPoissonSample.measurable_forgetLocations
  have hOrd := ae_of_ae_map hσ.aemeasurable
    (MarkedPoissonSample.map_law_forgetLocations.symm ▸ PlanarPoissonSample.ae_radialLabel_strictMono_and_range)
  have hAtoms := ae_of_ae_map hσ.aemeasurable
    (MarkedPoissonSample.map_law_forgetLocations.symm ▸ PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint)
  filter_upwards [hOrd, hAtoms] with x hO hA
  intro r
  obtain ⟨N, hN⟩ := MarkedPoissonSample.exists_radius_lt_nearestMarkedPoint x hO.1 hA (r : ℝ)
  exact ⟨N, fun j hj ↦ hN.trans_le (hO.1.monotone hj)⟩

theorem ae_escapes_poissonAnchorDirectionPoints (left : Bool) (Q : ProbabilityMeasure Y) :
    ∀ᵐ p ∂(MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))),
      escapesSpectralBalls anchorDirectionSpectrum (anchorDirectionPoints left (poissonOrderedAnchorDirectionObservation p)) :=
  (measurePreserving_fst (μ := MarkedPoissonSample.law)
    (ν := (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)))).quasiMeasurePreserving.ae
    ae_escapes_nearestMarkedSpectra

set_option maxHeartbeats 1400000 in
theorem tendsto_anchorDirectionPointProcessLaw_of_orderedObservations
    [PseudoMetrizableSpace Y] [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {D : ∀ n, (Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n))
    (μ : ∀ n, Measure (FullAnchorInput (W n) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure (MarkedPoissonSample.State × (ℕ → Y))) [IsProbabilityMeasure ν]
    (hEscape : ∀ᵐ p ∂ν, escapesSpectralBalls anchorDirectionSpectrum
      (anchorDirectionPoints left (poissonOrderedAnchorDirectionObservation p)))
    (hOrdered : Tendsto (fun n ↦ observationLaw (μ n)
      (measurable_periodicOrderedAnchorDirectionObservation left (s n) (z n) (hD n))) atTop
      (𝓝 (observationLaw ν measurable_poissonOrderedAnchorDirectionObservation))) :
    Tendsto (fun n ↦ observationLaw (μ n) (measurable_periodicAnchorDirectionPointProcess left (s n) (z n) (hD n)))
      atTop (𝓝 (observationLaw ν (measurable_poissonAnchorDirectionPointProcess left))) := by
  let A n := periodicOrderedAnchorDirectionObservation (L := L n) left (s n) (z n) (D n)
  let Z := poissonOrderedAnchorDirectionObservation (Y := Y)
  have hA n : Measurable (A n) := measurable_periodicOrderedAnchorDirectionObservation left (s n) (z n) (hD n)
  have hZ : Measurable Z := measurable_poissonOrderedAnchorDirectionObservation
  obtain ⟨P, hPoisson, hFull, hAS⟩ :=
    exists_fullSequenceObservationCoupling_of_pseudometrizable μ ν A hA Z hZ hOrdered
  let S := ((MarkedPoissonSample.State × (ℕ → Y)) × ℝ) × (∀ n, FullAnchorInput (W n) (L n))
  let τ (p : S) := p.1.1
  let π n (p : S) := p.2 n
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hPoisson⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp
    (hτ.map_eq.symm ▸ inferInstanceAs (IsProbabilityMeasure ν))
  have hEsc := hτ.quasiMeasurePreserving.ae hEscape
  apply tendsto_observationLaw_of_measurePreserving_coupling P μ ν hπ hτ
    (fun n ↦ measurable_periodicAnchorDirectionPointProcess left (s n) (z n) (hD n))
    (measurable_poissonAnchorDirectionPointProcess left)
  filter_upwards [hAS, hEsc] with p hp he
  have hPaths := (continuous_anchorDirectionPoints (Y := Y) left).continuousAt.tendsto.comp hp
  apply tendsto_finiteOrderedAtoms_of_orderedConvergence continuous_anchorDirectionSpectrum he _ _
    (show Tendsto (fun n ↦ Fintype.card (Site (W n) (L n))) atTop atTop by simpa only [card_site] using hN)
    _ hPaths
  intro n j k hjk hk
  have hj := hjk.trans_lt hk
  change ‖(periodicNearestMarkedPoint false left (s n) (z n) (p.2 n).1
    (rankIndexWithFallback _ j).val).1‖ ≤
    ‖(periodicNearestMarkedPoint false left (s n) (z n) (p.2 n).1
    (rankIndexWithFallback _ k).val).1‖
  exact monotone_periodicNearestMarkedPoint_norm left (s n) (z n) (p.2 n).1
    (show (rankIndexWithFallback _ j).val ≤ (rankIndexWithFallback _ k).val by
      rw [rankIndexWithFallback_val_eq hj, rankIndexWithFallback_val_eq hk]
      exact hjk)

set_option maxHeartbeats 1400000 in
theorem tendsto_periodicAnchorDirectionPointProcessLaw [PseudoMetrizableSpace Y] [T2Space Y]
    [RegularSpace Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y]
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {D : ∀ n, (Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n)) (Q : ProbabilityMeasure Y)
    (hOrdered : Tendsto (fun n ↦ periodicProjectedOrderedAnchorDirectionLaw (L := L n) (fun _ ↦ left) (s n) (z n) (hD n))
      atTop (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
        (iidOrderedAnchorDirectionLaw Q)))) :
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (measurable_periodicAnchorDirectionPointProcess left (s n) (z n) (hD n))) atTop
      (𝓝 (observationLaw (MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)))
        (measurable_poissonAnchorDirectionPointProcess left))) := by
  rw [← poissonOrderedAnchorDirectionObservation_law Q] at hOrdered
  exact tendsto_anchorDirectionPointProcessLaw_of_orderedObservations W L hN left s z hD
    (fun n ↦ fullOrientedLineAnchorLaw (W n) (L n))
    (MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)))
    (ae_escapes_poissonAnchorDirectionPoints left Q) hOrdered

end NHBandPoisson
