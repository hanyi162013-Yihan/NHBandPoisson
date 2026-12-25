module

public import NHBandPoisson.PeriodicOrderedSampledAnchorProfileLaw
public import NHBandPoisson.PlanarVagueProperMap

/-! Whole-plane point measures with sampled maximizing block locations
and full circular profiles centered at their individual anchors. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric Function Topology
open scoped Classical CompactlySupported ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

abbrev SampledAnchorProfilePoint := Bool × ((ℂ × ℝ) × CircleBlockProfileMark)

abbrev SampledAnchorProfileObservation := LocallyFiniteBorelObservation SampledAnchorProfilePoint

variable {W L : ℕ}

local notation "Index" => Fin (Fintype.card (Site W L))

theorem periodicNearestMarkedPoint_eq_radialRankLineIndex (left : Bool) (s : ℝ) (z : ℂ)
    (r : Index) (A : BandMatrix W L) :
    periodicNearestMarkedPoint false left s z A r.val =
      periodicLocationPoints false left s z A (periodicRadialRankLineIndex left s z r A) := by
  rw [periodicNearestMarkedPoint, nearestFiniteMarkedPoint,
    finiteRankedReadout_eq _ _ (finiteTieRank_periodicRadialRankLineIndex left s z r A)]

theorem monotone_periodicNearestMarkedPoint_norm (left : Bool) (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    Monotone (fun r : Index ↦ ‖(periodicNearestMarkedPoint false left s z A r.val).1‖) := by
  intro r t hrt
  change ‖(periodicNearestMarkedPoint false left s z A r.val).1‖ ≤
    ‖(periodicNearestMarkedPoint false left s z A t.val).1‖
  rw [periodicNearestMarkedPoint_eq_radialRankLineIndex, periodicNearestMarkedPoint_eq_radialRankLineIndex]
  by_contra! h
  let f (j : Index) := ‖(periodicLocationPoints false left s z A j).1‖
  have hlt : toLex (f (periodicRadialRankLineIndex left s z t A), periodicRadialRankLineIndex left s z t A) <
      toLex (f (periodicRadialRankLineIndex left s z r A), periodicRadialRankLineIndex left s z r A) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  have hRank := finiteStrictRank_lt_of_lt (fun j : Index ↦ toLex (f j, j)) hlt
  change finiteTieRank f (periodicRadialRankLineIndex left s z t A) <
    finiteTieRank f (periodicRadialRankLineIndex left s z r A) at hRank
  rw [finiteTieRank_periodicRadialRankLineIndex, finiteTieRank_periodicRadialRankLineIndex] at hRank
  exact (not_lt_of_ge hrt) hRank

theorem bijective_periodicRadialRankLineIndex (left : Bool) (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    Bijective (fun r : Index ↦ periodicRadialRankLineIndex left s z r A) := by
  apply Finite.injective_iff_bijective.mp
  intro r t h
  have hRank := congrArg
    (finiteTieRank (fun j ↦ ‖(periodicLocationPoints false left s z A j).1‖)) h
  rw [finiteTieRank_periodicRadialRankLineIndex, finiteTieRank_periodicRadialRankLineIndex] at hRank
  exact Fin.ext hRank

variable [NeZero L]

def periodicSampledAnchorProfileObservation (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) :
    SampledAnchorProfileObservation :=
  finite (FiniteBorelObservation.ofAtoms (Finset.univ : Finset (Bool × Index))
    (fun i ↦ (i.1, fullSampledRankObservation i.1 s z i.2 p)))

theorem measurable_periodicSampledAnchorProfileObservation (s : ℝ) (z : ℂ) :
    Measurable (periodicSampledAnchorProfileObservation (W := W) (L := L) s z) := by
  apply (continuous_finite_ofAtoms Finset.univ).measurable.comp
  exact Measurable.of_eval fun i ↦ measurable_const.prodMk
    (measurable_fullSampledRankObservation i.1 s z i.2)

namespace MarkedPoissonSample

def sampledAnchorProfilePoint (p : OrientedBarycenterPoint) : SampledAnchorProfilePoint :=
  (p.1, p.2, circleZeroProfileMark)

theorem isProperMap_sampledAnchorProfilePoint : IsProperMap sampledAnchorProfilePoint := by
  have hClosed : IsClosedEmbedding (fun x : ℂ × ℝ ↦ (x, circleZeroProfileMark)) := by
    refine ⟨isEmbedding_prodMkLeft _, ?_⟩
    rw [show range (fun x : ℂ × ℝ ↦ (x, circleZeroProfileMark)) = Prod.snd ⁻¹' {circleZeroProfileMark} by
      ext ⟨x, y⟩
      simp [eq_comm]]
    exact isClosed_singleton.preimage continuous_snd
  exact isProperMap_id.prodMap hClosed.isProperMap

def sampledAnchorProfileAtoms (x : State) : Measure SampledAnchorProfilePoint :=
  (atoms x).map sampledAnchorProfilePoint

instance (x : State) : IsLocallyFiniteMeasure (sampledAnchorProfileAtoms x) := by
  constructor
  intro p
  obtain ⟨K, hK, hp⟩ := exists_compact_mem_nhds p
  refine ⟨K, hp, ?_⟩
  rw [sampledAnchorProfileAtoms, Measure.map_apply isProperMap_sampledAnchorProfilePoint.continuous.measurable
    hK.isClosed.measurableSet]
  exact (isProperMap_sampledAnchorProfilePoint.isCompact_preimage hK).measure_lt_top

def sampledAnchorProfileConfiguration (x : State) : SampledAnchorProfileObservation :=
  ⟨sampledAnchorProfileAtoms x, inferInstance⟩

theorem continuous_sampledAnchorProfileConfiguration : Continuous sampledAnchorProfileConfiguration := by
  apply continuous_iff_testIntegral.mpr
  intro f
  let F := sampledAnchorProfilePoint
  have hF := isProperMap_sampledAnchorProfilePoint
  let g : C_c(OrientedBarycenterPoint, ℝ) :=
    ⟨⟨f ∘ F, f.continuous.comp hF.continuous⟩, by
      apply (hF.isCompact_preimage f.hasCompactSupport).of_isClosed_subset isClosed_closure
      exact closure_minimal (fun _ hx ↦ subset_closure hx) (isClosed_closure.preimage hF.continuous)⟩
  have he (x : State) : testIntegral f (sampledAnchorProfileConfiguration x) =
      testIntegral g (configuration x) :=
    integral_map hF.continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [show testIntegral f ∘ sampledAnchorProfileConfiguration = testIntegral g ∘ configuration from funext he]
  exact (continuous_testIntegral g).comp continuous_configuration

end MarkedPoissonSample

end NHBandPoisson
