module

public import NHBandPoisson.PeriodicRadialRankCircleProfileLimit
public import NHBandPoisson.ObservationPairWithConstantLimit
public import NHBandPoisson.UniformRingBlockGrid

/-! The eigenvalue at a fixed rank converges jointly with its
centered circular profile and original normalized anchor. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Metric
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

instance : CompactSpace CircleBlockProfileMark :=
  (LevyProkhorov.probabilityMeasureHomeomorph (Ω := UnitAddCircle)).compactSpace

abbrev CenteredRankObservation := (ℂ × CircleBlockProfileMark) × ℝ

instance : BorelSpace CenteredRankObservation := by
  have : SecondCountableTopology CircleBlockProfileMark := inferInstance
  have : BorelSpace (ℂ × CircleBlockProfileMark) := inferInstance
  infer_instance

variable {W L : ℕ}

def periodicRadialRankUnfoldedEigenvalue (left : Bool) (s : ℝ) (z : ℂ)
    (r : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) : ℂ :=
  (periodicNearestBlockProfile left s z A r.val).1

theorem measurable_periodicRadialRankUnfoldedEigenvalue (left : Bool) (s : ℝ) (z : ℂ)
    (r : Fin (Fintype.card (Site W L))) : Measurable (periodicRadialRankUnfoldedEigenvalue left s z r) :=
  measurable_fst.comp (measurable_periodicNearestBlockProfile left s z r.val)

theorem periodicRadialRankUnfoldedEigenvalue_rotateRingBlocks [NeZero L] (left : Bool) (s : ℝ) (z : ℂ)
    (r : Fin (Fintype.card (Site W L))) (a : Fin L) (A : BandMatrix W L) :
    periodicRadialRankUnfoldedEigenvalue left s z r (rotateRingBlocks a A) =
      periodicRadialRankUnfoldedEigenvalue left s z r A := by
  unfold periodicRadialRankUnfoldedEigenvalue
  rw [periodicNearestBlockProfile_fst_eq_radialRankEigenvalue, periodicNearestBlockProfile_fst_eq_radialRankEigenvalue,
    periodicRadialRankEigenvalue_rotateRingBlocks]

def poissonRadialRankSpectralLaw (q : ℕ) : ProbabilityMeasure ℂ :=
  observationLaw MarkedPoissonSample.law
    (measurable_fst.comp (MarkedPoissonSample.measurable_nearestMarkedPoint q))

theorem tendsto_periodicRadialRankUnfoldedEigenvalueLaw (hWeak : BulkPeriodicNearestBlockProfileLaw)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (q : ℕ)
    (r : ∀ n, Fin (Fintype.card (Site (W n) (L n)))) (hr : ∀ᶠ n in atTop, (r n).val = q) (left : Bool) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
      (measurable_periodicRadialRankUnfoldedEigenvalue left (s n) (z n) (r n))) atTop
      (𝓝 (poissonRadialRankSpectralLaw q)) := by
  intro s
  let G (x : NearestBlockProfileObservation) := (x.1 q left).1
  have hG : Continuous G := continuous_fst.comp
    ((continuous_apply left).comp ((continuous_apply q).comp continuous_fst))
  let F n := periodicNearestBlockProfileObservation (W := W n) (L := L n) (s n) (z n)
  have hF n : Measurable (F n) := measurable_periodicNearestBlockProfileObservation (s n) (z n)
  have hT := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hWeak δ hδ hδ' W L hW hL hN hScale z hz) hG
  have hTarget : (observationLaw MarkedPoissonSample.law measurable_poissonNearestBlockProfileObservation).map G =
      poissonRadialRankSpectralLaw q := by
    apply ProbabilityMeasure.toMeasure_injective
    change (MarkedPoissonSample.law.map poissonNearestBlockProfileObservation).map G = _
    rw [Measure.map_map hG.measurable measurable_poissonNearestBlockProfileObservation]
    rfl
  rw [hTarget] at hT
  apply hT.congr'
  filter_upwards [hr] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  change (((matrixLaw (W n) (L n)).map (F n)).map G) = _
  rw [Measure.map_map hG.measurable (hF n)]
  change (matrixLaw (W n) (L n)).map (fun A ↦ (periodicNearestBlockProfile left (s n) (z n) A q).1) =
    (matrixLaw (W n) (L n)).map (fun A ↦ (periodicNearestBlockProfile left (s n) (z n) A (r n).val).1)
  rw [hn]

variable [NeZero L]

def periodicCenteredRankObservation (left : Bool) (s : ℝ) (z : ℂ) (r : Fin (Fintype.card (Site W L)))
    (p : BandMatrix W L × Fin L) : CenteredRankObservation :=
  let A := (centerAtRingAnchor p).1
  ((periodicRadialRankUnfoldedEigenvalue left s z r A,
    periodicSelectedCircleProfileMark left (periodicRadialRankLineIndex left s z r) A), blockCoordinate p.2)

theorem measurable_periodicCenteredRankObservation (left : Bool) (s : ℝ) (z : ℂ)
    (r : Fin (Fintype.card (Site W L))) : Measurable (periodicCenteredRankObservation left s z r) := by
  have hE := measurable_periodicRadialRankUnfoldedEigenvalue left s z r
  have hP := measurable_periodicSelectedCircleProfileMark left (measurable_periodicRadialRankLineIndex left s z r)
  change Measurable (Prod.map (fun A ↦ (periodicRadialRankUnfoldedEigenvalue left s z r A,
    periodicSelectedCircleProfileMark left (periodicRadialRankLineIndex left s z r) A)) blockCoordinate ∘ centerAtRingAnchor)
  exact ((hE.prodMk hP).prodMap Measurable.of_discrete).comp measurable_centerAtRingAnchor

def periodicCenteredRankObservationLaw (left : Bool) (s : ℝ) (z : ℂ)
    (r : Fin (Fintype.card (Site W L))) : ProbabilityMeasure CenteredRankObservation :=
  let : IsProbabilityMeasure (periodicRadialRankAnchorLaw left s z r) :=
    isProbabilityMeasure_selectedLineAnchorLaw left (measurable_periodicRadialRankLineIndex left s z r)
  observationLaw (periodicRadialRankAnchorLaw left s z r) (measurable_periodicCenteredRankObservation left s z r)

theorem periodicCenteredRankObservationLaw_eq_prod (left : Bool) (s : ℝ) (z : ℂ)
    (r : Fin (Fintype.card (Site W L))) :
    let : IsProbabilityMeasure (periodicRadialRankCenteredLaw left s z r) :=
      isProbabilityMeasure_periodicRadialRankCenteredLaw left s z r
    periodicCenteredRankObservationLaw left s z r =
      (observationLaw (periodicRadialRankCenteredLaw left s z r)
        ((measurable_periodicRadialRankUnfoldedEigenvalue left s z r).prodMk
          (measurable_periodicSelectedCircleProfileMark left (measurable_periodicRadialRankLineIndex left s z r)))).prod
        (uniformRingBlockCoordinateLaw L) := by
  let : IsProbabilityMeasure (periodicRadialRankCenteredLaw left s z r) :=
    isProbabilityMeasure_periodicRadialRankCenteredLaw left s z r
  have : Nonempty (Fin L) := ⟨0⟩
  apply ProbabilityMeasure.toMeasure_injective
  let V (A : BandMatrix W L) := (periodicRadialRankUnfoldedEigenvalue left s z r A,
    periodicSelectedCircleProfileMark left (periodicRadialRankLineIndex left s z r) A)
  have hV : Measurable V := (measurable_periodicRadialRankUnfoldedEigenvalue left s z r).prodMk
    (measurable_periodicSelectedCircleProfileMark left (measurable_periodicRadialRankLineIndex left s z r))
  have hB : Measurable (blockCoordinate (L := L)) := Measurable.of_discrete
  change (periodicRadialRankAnchorLaw left s z r).map (Prod.map V blockCoordinate ∘ centerAtRingAnchor) =
    ((periodicRadialRankCenteredLaw left s z r).map V).prod ((uniformOn (univ : Set (Fin L))).map blockCoordinate)
  rw [← Measure.map_map (hV.prodMap hB) measurable_centerAtRingAnchor,
    map_periodicRadialRankAnchorLaw_centerAtRingAnchor, Measure.map_prod_map _ _ hV hB]

omit [NeZero L] in
def BulkPeriodicCenteredRankJointLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ q : ℕ,
      ∀ (r : ∀ n, Fin (Fintype.card (Site (W n) (L n)))), (∀ᶠ n in atTop, (r n).val = q) →
        ∀ left : Bool,
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          Tendsto (fun n ↦ periodicCenteredRankObservationLaw left (s n) (z n) (r n)) atTop
            (𝓝 (((poissonRadialRankSpectralLaw q).map (fun w ↦ (w, circleZeroProfileMark))).prod
              (⟨uniformBlockLocationLaw, inferInstance⟩ : ProbabilityMeasure ℝ)))

omit [NeZero L] in
theorem bulkPeriodicCenteredRankJointLaw_of_centeredLimit_and_nearestLaw
    (hProfile : BulkPeriodicRadialRankCenteredCircleProfileLimit) (hWeak : BulkPeriodicNearestBlockProfileLaw) :
    BulkPeriodicCenteredRankJointLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q r hr left
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let f n := periodicRadialRankUnfoldedEigenvalue left (s n) (z n) (r n)
  let select n := periodicRadialRankLineIndex left (s n) (z n) (r n)
  let g n := periodicSelectedCircleProfileMark left (select n)
  let μ n := periodicRadialRankCenteredLaw left (s n) (z n) (r n)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ isProbabilityMeasure_periodicRadialRankCenteredLaw left _ _ _
  have hf n : Measurable (f n) := measurable_periodicRadialRankUnfoldedEigenvalue left _ _ _
  have hs n : Measurable (select n) := measurable_periodicRadialRankLineIndex left _ _ _
  have hg n : Measurable (g n) := measurable_periodicSelectedCircleProfileMark left (hs n)
  have he n : observationLaw (μ n) (hf n) = observationLaw (matrixLaw (W n) (L n)) (hf n) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact map_centeredSelectedEigenlineLaw_eq_of_invariant left (hs n)
      (periodicRadialRankLineIndex_rotateRingBlocks left _ _ _) (f n) (hf n)
      (periodicRadialRankUnfoldedEigenvalue_rotateRingBlocks left _ _ _)
  have hF : Tendsto (fun n ↦ observationLaw (μ n) (hf n)) atTop (𝓝 (poissonRadialRankSpectralLaw q)) := by
    simp_rw [he]
    exact tendsto_periodicRadialRankUnfoldedEigenvalueLaw hWeak δ hδ hδ' W L hW hL hN hScale z hz q r hr left
  have hG : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {A | ε < dist (g n A) circleZeroProfileMark}) atTop (𝓝 0) :=
    fun ε hε ↦ hProfile δ hδ hδ' W L hW hL hN hScale z hz q r hr left ε hε
  have hJ := tendsto_pairObservationLaw_of_constant_second μ hf hg (poissonRadialRankSpectralLaw q)
    circleZeroProfileMark hF hG
  have hGrid := tendsto_uniformRingBlockCoordinateLaw L
    (tendsto_ringBlockCount_atTop_of_poissonScale W L hW hL hN hScale)
  simp only [periodicCenteredRankObservationLaw_eq_prod]
  change Tendsto (fun n ↦ (observationLaw (μ n) ((hf n).prodMk (hg n))).prod
    (uniformRingBlockCoordinateLaw (L n))) atTop _
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hJ.prodMk_nhds hGrid)

end NHBandPoisson
