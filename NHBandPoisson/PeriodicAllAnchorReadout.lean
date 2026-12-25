module

public import NHBandPoisson.PeriodicFamilyAnchorUniformSampler
public import NHBandPoisson.PeriodicFamilyAnchorSelectedCoordinate
public import NHBandPoisson.PeriodicCenteredRankJointLaw
public import NHBandPoisson.PeriodicSampledFamilyAnchorLimit

/-! Sample the maximizing blocks of every oriented eigenline once,
then read the chosen anchors and centered profiles in radial order. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped Classical

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev OrientedLineLabels (W L : ℕ) := Bool × Fin (Fintype.card (Site W L))

abbrev FullAnchorInput (W L : ℕ) := BandMatrix W L × (OrientedLineLabels W L → Fin L)

abbrev OrderedSampledAnchorProfiles := ℕ → Bool → (ℂ × ℝ) × CircleBlockProfileMark

instance : BorelSpace OrderedSampledAnchorProfiles := by
  have : SecondCountableTopology ((ℂ × ℝ) × CircleBlockProfileMark) := inferInstance
  have : BorelSpace ((ℂ × ℝ) × CircleBlockProfileMark) := inferInstance
  have : BorelSpace (Bool → (ℂ × ℝ) × CircleBlockProfileMark) := inferInstance
  infer_instance

variable {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

def fullOrientedLineAnchorLaw (W L : ℕ) [NeZero L] : Measure (FullAnchorInput W L) :=
  familyLineAnchorLaw (fun i : OrientedLineLabels W L ↦ i.1) (fun i _ ↦ i.2)

instance isProbabilityMeasure_fullOrientedLineAnchorLaw (W L : ℕ) [NeZero L] :
    IsProbabilityMeasure (fullOrientedLineAnchorLaw W L) :=
  isProbabilityMeasure_familyLineAnchorLaw _ (fun _ ↦ measurable_const)

theorem map_fst_fullOrientedLineAnchorLaw :
    (fullOrientedLineAnchorLaw W L).map Prod.fst = matrixLaw W L :=
  map_fst_familyLineAnchorLaw _ (fun _ ↦ measurable_const)

def fullAnchorSeedReadout (W L : ℕ) [NeZero L] : BandMatrix W L × ℝ → FullAnchorInput W L :=
  sampleFamilyLineAnchors (fun i : OrientedLineLabels W L ↦ i.1) (fun i _ ↦ i.2)

theorem measurable_fullAnchorSeedReadout :
    Measurable (fullAnchorSeedReadout W L) :=
  measurable_sampleFamilyLineAnchors _ (fun _ ↦ measurable_const)

theorem map_lift_fullAnchorSeedReadout {S : Type*} [MeasurableSpace S] (P : Measure S)
    {A : S → BandMatrix W L} (hA : Measurable A) (hMap : P.map A = matrixLaw W L) :
    (P.prod uniformBlockLocationLaw).map (fullAnchorSeedReadout W L ∘ Prod.map A id) =
      fullOrientedLineAnchorLaw W L :=
  map_prod_uniform_lift_familyLineAnchors P hA hMap _ (fun _ ↦ measurable_const)

def readFullRankAnchor (left : Bool) (s : ℝ) (z : ℂ) (r : Index) (p : FullAnchorInput W L) :
    BandMatrix W L × Fin L :=
  (p.1, p.2 (left, periodicRadialRankLineIndex left s z r p.1))

theorem measurable_readFullRankAnchor (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    Measurable (readFullRankAnchor left s z r) := by
  have hJ : Measurable (fun p : FullAnchorInput W L ↦ periodicRadialRankLineIndex left s z r p.1) :=
    (measurable_periodicRadialRankLineIndex left s z r).comp measurable_fst
  have hF (j : Index) : Measurable (fun p : FullAnchorInput W L ↦ (p.1, p.2 (left, j))) :=
    measurable_fst.prodMk ((measurable_pi_apply (left, j)).comp measurable_snd)
  exact measurable_selectedReadout hJ hF

theorem map_fullOrientedLineAnchorLaw_readFullRankAnchor (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    (fullOrientedLineAnchorLaw W L).map (readFullRankAnchor left s z r) =
      periodicRadialRankAnchorLaw left s z r :=
  map_familyLineAnchorLaw_select_coordinate _ (fun _ ↦ measurable_const) left (fun j ↦ (left, j))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (measurable_periodicRadialRankLineIndex left s z r)

theorem map_fullOrientedLineAnchorLaw_readCenteredRankMatrix (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    (fullOrientedLineAnchorLaw W L).map ((Prod.fst ∘ centerAtRingAnchor) ∘ readFullRankAnchor left s z r) =
      periodicRadialRankCenteredLaw left s z r := by
  rw [← Measure.map_map (measurable_fst.comp measurable_centerAtRingAnchor) (measurable_readFullRankAnchor left s z r),
    map_fullOrientedLineAnchorLaw_readFullRankAnchor]
  exact map_fst_centerAtRingAnchor_selected left (measurable_periodicRadialRankLineIndex left s z r)
    (periodicRadialRankLineIndex_rotateRingBlocks left s z r)

def fullSampledRankObservation (left : Bool) (s : ℝ) (z : ℂ) (r : Index) (p : FullAnchorInput W L) :
    (ℂ × ℝ) × CircleBlockProfileMark :=
  let a := readFullRankAnchor left s z r p
  (((periodicNearestMarkedPoint false left s z p.1 r.val).1, blockCoordinate a.2),
    periodicSelectedCircleProfileMark left (periodicRadialRankLineIndex left s z r) (centerAtRingAnchor a).1)

theorem measurable_fullSampledRankObservation (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    Measurable (fullSampledRankObservation left s z r) := by
  have hR := measurable_readFullRankAnchor left s z r
  have hW : Measurable (fun p : FullAnchorInput W L ↦ (periodicNearestMarkedPoint false left s z p.1 r.val).1) :=
    measurable_fst.comp ((measurable_periodicNearestMarkedPoint false left s z r.val).comp measurable_fst)
  have hA : Measurable (fun p : FullAnchorInput W L ↦ blockCoordinate (readFullRankAnchor left s z r p).2) :=
    (Measurable.of_discrete : Measurable (blockCoordinate (L := L))).comp (measurable_snd.comp hR)
  have hP := measurable_periodicSelectedCircleProfileMark left (measurable_periodicRadialRankLineIndex left s z r)
  exact (hW.prodMk hA).prodMk (hP.comp ((measurable_fst.comp measurable_centerAtRingAnchor).comp hR))

def rankIndexWithFallback (m : ℕ) [NeZero m] (q : ℕ) : Fin m :=
  if h : q < m then ⟨q, h⟩ else 0

omit [NeZero L] in
theorem rankIndexWithFallback_val_eq {m : ℕ} [NeZero m] {q : ℕ} (hq : q < m) :
    (rankIndexWithFallback m q).val = q := by rw [rankIndexWithFallback, dite_eq_left hq]

def orderedFullSampledAnchorProfiles [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) :
    OrderedSampledAnchorProfiles :=
  fun q left ↦ fullSampledRankObservation left s z (rankIndexWithFallback _ q) p

theorem measurable_orderedFullSampledAnchorProfiles [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ) :
    Measurable (orderedFullSampledAnchorProfiles (W := W) (L := L) s z) :=
  Measurable.of_eval fun q ↦ Measurable.of_eval fun left ↦
    measurable_fullSampledRankObservation left s z (rankIndexWithFallback _ q)

def poissonOrderedSampledAnchorProfiles (x : MarkedPoissonSample.State) : OrderedSampledAnchorProfiles :=
  fun q _ ↦ (MarkedPoissonSample.nearestMarkedPoint x q, circleZeroProfileMark)

theorem measurable_poissonOrderedSampledAnchorProfiles : Measurable poissonOrderedSampledAnchorProfiles :=
  Measurable.of_eval fun q ↦ Measurable.of_eval fun _ ↦
    (MarkedPoissonSample.measurable_nearestMarkedPoint q).prodMk measurable_const

end NHBandPoisson
