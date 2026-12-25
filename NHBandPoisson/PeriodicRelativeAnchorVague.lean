module

public import NHBandPoisson.PeriodicOrderedRelativeAnchors
public import NHBandPoisson.PeriodicSampledAnchorVagueLaw
public import NHBandPoisson.LocallyFiniteVagueMovingMap

/-! The whole-plane observation can keep both the original sampled
anchor and its displacement from the reference anchor on the circle. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

abbrev RelativeSampledAnchorProfilePoint := SampledAnchorProfilePoint × UnitAddCircle

abbrev RelativeSampledAnchorVagueObservation := LocallyFiniteBorelObservation RelativeSampledAnchorProfilePoint

abbrev RelativeSampledAnchorJointObservation := OrderedRelativeAnchorProfiles × RelativeSampledAnchorVagueObservation

instance : BorelSpace RelativeSampledAnchorJointObservation := by
  have : SecondCountableTopology OrderedRelativeAnchorProfiles := inferInstance
  have : SecondCountableTopology RelativeSampledAnchorVagueObservation := inferInstance
  infer_instance

def attachAnchorDisplacement (p : ℝ × SampledAnchorProfilePoint) : RelativeSampledAnchorProfilePoint :=
  (p.2, (↑(p.2.2.1.2 - p.1) : UnitAddCircle))

theorem continuous_attachAnchorDisplacement : Continuous attachAnchorDisplacement := by
  have hAnchor : Continuous (fun p : ℝ × SampledAnchorProfilePoint ↦ p.2.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  exact continuous_snd.prodMk ((AddCircle.continuous_mk' 1).comp (hAnchor.sub continuous_fst))

theorem isProperMap_attachAnchorDisplacement (t : ℝ) : IsProperMap (fun p ↦ attachAnchorDisplacement (t, p)) := by
  let d (p : SampledAnchorProfilePoint) := (↑(p.2.1.2 - t) : UnitAddCircle)
  have hd : Continuous d := continuous_snd.comp (continuous_attachAnchorDisplacement.comp
    (continuous_const.prodMk continuous_id))
  change IsProperMap (fun p ↦ (p, d p))
  apply IsClosedEmbedding.isProperMap
  refine ⟨isEmbedding_graph hd, ?_⟩
  rw [show range (fun p ↦ (p, d p)) = {q : RelativeSampledAnchorProfilePoint | q.2 = d q.1} by
    ext ⟨p, x⟩
    constructor
    · rintro ⟨q, hq⟩
      rcases hq with ⟨rfl, rfl⟩
      rfl
    · intro hx
      exact ⟨p, Prod.ext rfl hx.symm⟩]
  exact isClosed_eq continuous_snd (hd.comp continuous_fst)

def attachAnchorDisplacementObservation (q : ℝ × SampledAnchorProfileObservation) :
    RelativeSampledAnchorVagueObservation :=
  mapProper (isProperMap_attachAnchorDisplacement q.1) q.2

theorem continuous_attachAnchorDisplacementObservation : Continuous attachAnchorDisplacementObservation := by
  apply continuous_iff_seqContinuous.mpr
  intro q p hp
  let : MetricSpace SampledAnchorProfilePoint := metrizableSpaceMetric SampledAnchorProfilePoint
  exact tendsto_mapProper_family attachAnchorDisplacement (fun p ↦ p.2.1)
    continuous_attachAnchorDisplacement (continuous_fst.comp continuous_snd)
    (fun _ _ ↦ rfl) isProperMap_attachAnchorDisplacement hp.fst_nhds hp.snd_nhds

def relativeSampledAnchorJointObservation (r : ℕ) (ref : Bool) (x : SampledAnchorProfileJointObservation) :
    RelativeSampledAnchorJointObservation :=
  let y := relativeOrderedAnchorProfiles r ref x.1
  (y, attachAnchorDisplacementObservation (y.1, x.2))

theorem continuous_relativeSampledAnchorJointObservation (r : ℕ) (ref : Bool) :
    Continuous (relativeSampledAnchorJointObservation r ref) := by
  have h := (continuous_relativeOrderedAnchorProfiles r ref).comp
    (continuous_fst : Continuous (Prod.fst : SampledAnchorProfileJointObservation → OrderedSampledAnchorProfiles))
  exact h.prodMk (continuous_attachAnchorDisplacementObservation.comp
    ((continuous_fst.comp h).prodMk continuous_snd))

theorem MarkedPoissonSample.ae_relativeSampledAnchorVague_eq_sum (r : ℕ) (ref : Bool) :
    ∀ᵐ x ∂law, (relativeSampledAnchorJointObservation r ref (poissonSampledAnchorProfileJointObservation x)).2.measure =
      Measure.sum (fun i : Bool × ℕ ↦ Measure.dirac
        (attachAnchorDisplacement ((nearestMarkedPoint x r).2, i.1, poissonOrderedSampledAnchorProfiles x i.2 i.1))) := by
  filter_upwards [ae_sampledAnchorProfileAtoms_eq_sum_radial] with x hx
  let t := (nearestMarkedPoint x r).2
  let f (q : SampledAnchorProfilePoint) := attachAnchorDisplacement (t, q)
  have hF : Measurable f := (isProperMap_attachAnchorDisplacement t).continuous.measurable
  change (sampledAnchorProfileAtoms x).map f = _
  rw [hx, Measure.map_sum hF.aemeasurable]
  simp_rw [Measure.map_dirac' hF]
  rfl

def BulkPeriodicRelativeAnchorJointCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∃ P : Measure (FullAnchorCouplingSpace W L),
        P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
          (∀ n, P.map (fun p ↦ p.2 n) = fullOrientedLineAnchorLaw (W n) (L n)) ∧
          ∀ᵐ p ∂P, ∀ r ref,
            Tendsto (fun n ↦ relativeSampledAnchorJointObservation r ref
              (periodicSampledAnchorProfileJointObservation (s n) (z n) (p.2 n))) atTop
                (𝓝 (relativeSampledAnchorJointObservation r ref (poissonSampledAnchorProfileJointObservation p.1.1)))

theorem bulkPeriodicRelativeAnchorJointCoupling_of_joint
    (hCoupling : BulkPeriodicSampledAnchorProfileJointCoupling) : BulkPeriodicRelativeAnchorJointCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  obtain ⟨P, hPoisson, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  refine ⟨P, hPoisson, hFull, ?_⟩
  filter_upwards [hAS] with p hp
  exact fun r ref ↦ (continuous_relativeSampledAnchorJointObservation r ref).continuousAt.tendsto.comp hp

def BulkPeriodicRelativeAnchorJointLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ r ref,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        ((continuous_relativeSampledAnchorJointObservation r ref).measurable.comp
          (measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)))) atTop
        (𝓝 (observationLaw MarkedPoissonSample.law
          ((continuous_relativeSampledAnchorJointObservation r ref).measurable.comp
            measurable_poissonSampledAnchorProfileJointObservation)))

theorem bulkPeriodicRelativeAnchorJointLaw_of_coupling
    (hCoupling : BulkPeriodicRelativeAnchorJointCoupling) : BulkPeriodicRelativeAnchorJointLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz r ref
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  obtain ⟨P, hPoisson, hFull, hT⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hPoisson⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hPoisson.symm ▸ inferInstance)
  have hR := (continuous_relativeSampledAnchorJointObservation r ref).measurable
  exact tendsto_observationLaw_of_measurePreserving_coupling P μ ν hπ hτ
    (fun n ↦ hR.comp (measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)))
    (hR.comp measurable_poissonSampledAnchorProfileJointObservation) (hT.mono fun _ h ↦ h r ref)

end NHBandPoisson
