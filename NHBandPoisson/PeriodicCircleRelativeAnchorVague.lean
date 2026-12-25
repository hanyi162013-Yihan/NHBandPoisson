module

public import NHBandPoisson.PeriodicRelativeAnchorVague
public import NHBandPoisson.LocallyFiniteVagueWeightedProjection
public import Mathlib.Topology.UrysohnsLemma

/-! The whole-plane relative observation keeps the location on the
circle and the centered profile for every unfolded spectral point. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace Function
open scoped CompactlySupported ENNReal Topology

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 500000

namespace NHBandPoisson

open LocallyFiniteBorelObservation

abbrev CircleRelativeAnchorPoint := Bool × (ℂ × CircleBlockProfileMark × UnitAddCircle)

abbrev CircleRelativeAnchorVagueObservation := LocallyFiniteBorelObservation CircleRelativeAnchorPoint

def reorderRelativeAnchorPoint : RelativeSampledAnchorProfilePoint ≃ₜ CircleRelativeAnchorPoint × ℝ where
  toFun x := ((x.1.1, x.1.2.1.1, x.1.2.2, x.2), x.1.2.1.2)
  invFun x := ((x.1.1, (x.1.2.1, x.2), x.1.2.2.1), x.1.2.2.2)
  left_inv := by rintro ⟨⟨b, ⟨z, t⟩, p⟩, d⟩; rfl
  right_inv := by rintro ⟨⟨b, z, p, d⟩, t⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem exists_anchorIntervalCutoff :
    ∃ w : C_c(ℝ, ℝ), EqOn w 1 (Icc 0 1) ∧ ∀ t, w t ∈ Icc 0 1 := by
  have hs : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := fun _ ht ↦
    ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  obtain ⟨f, hOne, _, hCompact, hRange⟩ := exists_continuous_one_zero_of_isCompact isCompact_Icc
    isOpen_Ioo.isClosed_compl (disjoint_compl_right_iff_subset.mpr hs)
  exact ⟨⟨f, hCompact⟩, hOne, hRange⟩

def anchorIntervalCutoff : C_c(ℝ, ℝ) := exists_anchorIntervalCutoff.choose

theorem anchorIntervalCutoff_eq_one (t : ℝ) (ht : t ∈ Icc 0 1) :
    anchorIntervalCutoff t = 1 := exists_anchorIntervalCutoff.choose_spec.1 ht

theorem anchorIntervalCutoff_mem (t : ℝ) : anchorIntervalCutoff t ∈ Icc 0 1 :=
  exists_anchorIntervalCutoff.choose_spec.2 t

def circleRelativeAnchorPoint (x : RelativeSampledAnchorProfilePoint) : CircleRelativeAnchorPoint :=
  (reorderRelativeAnchorPoint x).1

theorem continuous_circleRelativeAnchorPoint : Continuous circleRelativeAnchorPoint :=
  continuous_fst.comp reorderRelativeAnchorPoint.continuous

def circleRelativeAnchorVagueObservation (p : RelativeSampledAnchorVagueObservation) :
    CircleRelativeAnchorVagueObservation :=
  projectFirstWithCutoff anchorIntervalCutoff (fun t ↦ (anchorIntervalCutoff_mem t).2)
    (mapProper reorderRelativeAnchorPoint.isProperMap p)

theorem continuous_circleRelativeAnchorVagueObservation : Continuous circleRelativeAnchorVagueObservation :=
  (continuous_projectFirstWithCutoff anchorIntervalCutoff (fun t ↦ (anchorIntervalCutoff_mem t).1)
    (fun t ↦ (anchorIntervalCutoff_mem t).2)).comp (continuous_mapProper reorderRelativeAnchorPoint.isProperMap)

theorem circleRelativeAnchorVagueObservation_measure_eq
    (p : RelativeSampledAnchorVagueObservation) (hSupport : ∀ᵐ x ∂p.measure, x.1.2.1.2 ∈ Icc (0 : ℝ) 1) :
    (circleRelativeAnchorVagueObservation p).measure = p.measure.map circleRelativeAnchorPoint := by
  let e := reorderRelativeAnchorPoint
  have hE : Measurable e := e.continuous.measurable
  have hCut : ∀ᵐ x ∂p.measure.map e, anchorIntervalCutoff x.2 = 1 := by
    apply (ae_map_iff hE.aemeasurable _).mpr
    · exact hSupport.mono fun x hx ↦ anchorIntervalCutoff_eq_one x.1.2.1.2 hx
    exact measurableSet_eq_fun (anchorIntervalCutoff.continuous.measurable.comp measurable_snd) measurable_const
  rw [circleRelativeAnchorVagueObservation, projectFirstWithCutoff_measure_eq _ _ _ hCut]
  exact Measure.map_map measurable_fst hE

theorem periodicRelativeAnchorVague_mem_unitInterval {W L : ℕ} [NeZero L]
    [NeZero (Fintype.card (Site W L))] (r : ℕ) (ref : Bool) (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) :
    ∀ᵐ x ∂(relativeSampledAnchorJointObservation r ref
      (periodicSampledAnchorProfileJointObservation s z p)).2.measure, x.1.2.1.2 ∈ Icc (0 : ℝ) 1 := by
  let t := (relativeOrderedAnchorProfiles r ref (orderedFullSampledAnchorProfiles s z p)).1
  change ∀ᵐ x ∂(attachAnchorDisplacementObservation
    (t, periodicSampledAnchorProfileObservation s z p)).measure, x.1.2.1.2 ∈ _
  rw [attachAnchorDisplacementObservation, periodicSampledAnchorProfileObservation, mapProper_finite_ofAtoms]
  let I := Bool × Fin (Fintype.card (Site W L))
  change ∀ᵐ x ∂(∑ i : I, Measure.dirac
    (attachAnchorDisplacement (t, i.1, fullSampledRankObservation i.1 s z i.2 p))), x.1.2.1.2 ∈ _
  rw [← Measure.sum_fintype]
  refine Measure.ae_sum_iff.mpr fun i ↦ ?_
  rw [ae_dirac_eq, Filter.eventually_pure]
  exact blockCoordinate_mem_unitInterval (readFullRankAnchor i.1 s z i.2 p).2

theorem MarkedPoissonSample.ae_circleRelativeAnchorVague_eq_sum (r : ℕ) (ref : Bool) :
    ∀ᵐ x ∂law, (circleRelativeAnchorVagueObservation
      (relativeSampledAnchorJointObservation r ref (poissonSampledAnchorProfileJointObservation x)).2).measure =
      Measure.sum (fun i : Bool × ℕ ↦ Measure.dirac (circleRelativeAnchorPoint
        (attachAnchorDisplacement ((nearestMarkedPoint x r).2, i.1, poissonOrderedSampledAnchorProfiles x i.2 i.1)))) := by
  filter_upwards [ae_relativeSampledAnchorVague_eq_sum r ref, ae_marks_mem_unitInterval] with x hx hMarks
  have hSupport : ∀ᵐ y ∂(relativeSampledAnchorJointObservation r ref
      (poissonSampledAnchorProfileJointObservation x)).2.measure, y.1.2.1.2 ∈ Icc (0 : ℝ) 1 := by
    rw [hx]
    refine Measure.ae_sum_iff.mpr fun i ↦ ?_
    rw [ae_dirac_eq, Filter.eventually_pure]
    exact hMarks _ _
  have hF := continuous_circleRelativeAnchorPoint.measurable
  rw [circleRelativeAnchorVagueObservation_measure_eq _ hSupport, hx, Measure.map_sum hF.aemeasurable]
  simp_rw [Measure.map_dirac' hF]


theorem periodicCircleRelativeAnchorVague_measure_eq_sum {W L : ℕ} [NeZero L]
    [NeZero (Fintype.card (Site W L))] (r : ℕ) (ref : Bool) (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) :
    let t := (orderedFullSampledAnchorProfiles s z p r ref).1.2
    (circleRelativeAnchorVagueObservation (relativeSampledAnchorJointObservation r ref
      (periodicSampledAnchorProfileJointObservation s z p)).2).measure =
      ∑ i : Bool × Fin (Fintype.card (Site W L)), Measure.dirac (circleRelativeAnchorPoint
        (attachAnchorDisplacement (t, i.1, fullSampledRankObservation i.1 s z i.2 p))) := by
  dsimp only
  rw [circleRelativeAnchorVagueObservation_measure_eq _ (periodicRelativeAnchorVague_mem_unitInterval r ref s z p)]
  let t := (orderedFullSampledAnchorProfiles s z p r ref).1.2
  change (attachAnchorDisplacementObservation (t, periodicSampledAnchorProfileObservation s z p)).measure.map
    circleRelativeAnchorPoint = _
  rw [attachAnchorDisplacementObservation, periodicSampledAnchorProfileObservation, mapProper_finite_ofAtoms]
  let hF := continuous_circleRelativeAnchorPoint.measurable
  change (∑ i : Bool × Fin (Fintype.card (Site W L)), Measure.dirac
    (attachAnchorDisplacement (t, i.1, fullSampledRankObservation i.1 s z i.2 p))).map circleRelativeAnchorPoint = _
  rw [← Measure.mapₗ_apply_of_measurable hF, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hF, Measure.map_dirac' hF]
  rfl

abbrev CircleRelativeAnchorJointObservation := OrderedRelativeAnchorProfiles × CircleRelativeAnchorVagueObservation

instance : BorelSpace CircleRelativeAnchorJointObservation := by
  have : SecondCountableTopology OrderedRelativeAnchorProfiles := inferInstance
  have : SecondCountableTopology CircleRelativeAnchorVagueObservation := inferInstance
  infer_instance

def circleRelativeAnchorJointProjection (x : RelativeSampledAnchorJointObservation) :
    CircleRelativeAnchorJointObservation :=
  (x.1, circleRelativeAnchorVagueObservation x.2)

theorem continuous_circleRelativeAnchorJointProjection : Continuous circleRelativeAnchorJointProjection :=
  continuous_fst.prodMk (continuous_circleRelativeAnchorVagueObservation.comp continuous_snd)

def circleRelativeAnchorJointObservation (r : ℕ) (ref : Bool) (x : SampledAnchorProfileJointObservation) :
    CircleRelativeAnchorJointObservation :=
  circleRelativeAnchorJointProjection (relativeSampledAnchorJointObservation r ref x)

theorem continuous_circleRelativeAnchorJointObservation (r : ℕ) (ref : Bool) :
    Continuous (circleRelativeAnchorJointObservation r ref) :=
  continuous_circleRelativeAnchorJointProjection.comp (continuous_relativeSampledAnchorJointObservation r ref)

def BulkPeriodicCircleRelativeAnchorJointCoupling : Prop :=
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
            Tendsto (fun n ↦ circleRelativeAnchorJointObservation r ref
              (periodicSampledAnchorProfileJointObservation (s n) (z n) (p.2 n))) atTop
                (𝓝 (circleRelativeAnchorJointObservation r ref (poissonSampledAnchorProfileJointObservation p.1.1)))

theorem bulkPeriodicCircleRelativeAnchorJointCoupling_of_joint
    (hCoupling : BulkPeriodicRelativeAnchorJointCoupling) : BulkPeriodicCircleRelativeAnchorJointCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  obtain ⟨P, hPoisson, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  refine ⟨P, hPoisson, hFull, ?_⟩
  filter_upwards [hAS] with p hp
  exact fun r ref ↦ continuous_circleRelativeAnchorJointProjection.continuousAt.tendsto.comp (hp r ref)

def BulkPeriodicCircleRelativeAnchorJointLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ r ref,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        ((continuous_circleRelativeAnchorJointObservation r ref).measurable.comp
          (measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)))) atTop
        (𝓝 (observationLaw MarkedPoissonSample.law
          ((continuous_circleRelativeAnchorJointObservation r ref).measurable.comp
            measurable_poissonSampledAnchorProfileJointObservation)))

theorem bulkPeriodicCircleRelativeAnchorJointLaw_of_coupling
    (hCoupling : BulkPeriodicCircleRelativeAnchorJointCoupling) : BulkPeriodicCircleRelativeAnchorJointLaw := by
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
  have hR := (continuous_circleRelativeAnchorJointObservation r ref).measurable
  exact tendsto_observationLaw_of_measurePreserving_coupling P μ ν hπ hτ
    (fun n ↦ hR.comp (measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)))
    (hR.comp measurable_poissonSampledAnchorProfileJointObservation) (hT.mono fun _ h ↦ h r ref)

end NHBandPoisson
