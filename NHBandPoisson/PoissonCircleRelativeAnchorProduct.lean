module

public import NHBandPoisson.PeriodicCircleRelativeAnchorVague
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The circular displacement configuration can be constructed
from the planar Poisson sample and independent Haar marks alone. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

namespace NHBandPoisson

open LocallyFiniteBorelObservation

abbrev PoissonCircleOffsetInputs (r : ℕ) :=
  PlanarPoissonSample.State × (OtherNaturalRanks r → UnitAddCircle)

def poissonCircleOffsetProduct (r : ℕ) : Measure (PoissonCircleOffsetInputs r) :=
  PlanarPoissonSample.law.prod
    (Measure.infinitePi (fun _ : OtherNaturalRanks r ↦ (volume : Measure UnitAddCircle)))

def circleOffsetAtRank (r : ℕ) (u : OtherNaturalRanks r → UnitAddCircle) (j : ℕ) : UnitAddCircle :=
  if h : j ≠ r then u ⟨j, h⟩ else 0

theorem measurable_circleOffsetAtRank (r : ℕ) :
    Measurable (fun p : (OtherNaturalRanks r → UnitAddCircle) × ℕ ↦ circleOffsetAtRank r p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro j
  by_cases h : j ≠ r
  · simpa only [circleOffsetAtRank, dif_pos h] using
      (measurable_pi_apply (X := fun _ : OtherNaturalRanks r ↦ UnitAddCircle) (⟨j, h⟩ : OtherNaturalRanks r))
  · simpa only [circleOffsetAtRank, dif_neg h] using
      (measurable_const : Measurable fun _ : OtherNaturalRanks r → UnitAddCircle ↦ (0 : UnitAddCircle))

def circleOffsetRepresentative (u : UnitAddCircle) : ℝ :=
  (AddCircle.measurableEquivIco 1 0 u).val

theorem measurable_circleOffsetRepresentative : Measurable circleOffsetRepresentative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem circleOffsetRepresentative_mem (u : UnitAddCircle) : circleOffsetRepresentative u ∈ Icc (0 : ℝ) 1 := by
  have h := (AddCircle.measurableEquivIco 1 0 u).property
  change 0 ≤ (AddCircle.measurableEquivIco 1 0 u).val ∧ (AddCircle.measurableEquivIco 1 0 u).val ≤ 1
  exact ⟨h.1, (by simpa only [zero_add] using h.2.le)⟩

theorem coe_circleOffsetRepresentative (u : UnitAddCircle) :
    ((circleOffsetRepresentative u : ℝ) : UnitAddCircle) = u :=
  AddCircle.coe_equivIco

def markPoissonStateByCircleOffsets (r : ℕ) (p : PoissonCircleOffsetInputs r) : MarkedPoissonSample.State :=
  fun m ↦ ((p.1 m).1, fun j ↦ ((p.1 m).2 j,
    circleOffsetRepresentative (circleOffsetAtRank r p.2 (PlanarPoissonSample.radialLabelRank p.1 (m, j)))))

theorem measurable_markPoissonStateByCircleOffsets (r : ℕ) : Measurable (markPoissonStateByCircleOffsets r) := by
  apply Measurable.of_eval
  intro m
  have hM : Measurable (fun p : PoissonCircleOffsetInputs r ↦ p.1 m) :=
    (measurable_pi_apply m).comp measurable_fst
  apply hM.fst.prodMk
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply j).comp hM.snd).prodMk
    (measurable_circleOffsetRepresentative.comp ((measurable_circleOffsetAtRank r).comp
      (measurable_snd.prodMk ((PlanarPoissonSample.measurable_radialLabelRank (m, j)).comp measurable_fst))))

def circlePoissonConfiguration (x : MarkedPoissonSample.State) : CircleRelativeAnchorVagueObservation :=
  circleRelativeAnchorVagueObservation (attachAnchorDisplacementObservation
    (0, MarkedPoissonSample.sampledAnchorProfileConfiguration x))

theorem continuous_circlePoissonConfiguration : Continuous circlePoissonConfiguration :=
  continuous_circleRelativeAnchorVagueObservation.comp (continuous_attachAnchorDisplacementObservation.comp
    (continuous_const.prodMk MarkedPoissonSample.continuous_sampledAnchorProfileConfiguration))

def poissonCircleOffsetConfiguration (r : ℕ) (p : PoissonCircleOffsetInputs r) : CircleRelativeAnchorVagueObservation :=
  circlePoissonConfiguration (markPoissonStateByCircleOffsets r p)

theorem measurable_poissonCircleOffsetConfiguration (r : ℕ) : Measurable (poissonCircleOffsetConfiguration r) :=
  continuous_circlePoissonConfiguration.measurable.comp (measurable_markPoissonStateByCircleOffsets r)

theorem MarkedPoissonSample.circlePoissonConfiguration_measure_eq_sum (x : State)
    (hAtoms : sampledAnchorProfileAtoms x =
      Measure.sum (fun i : Bool × ℕ ↦ Measure.dirac (i.1, poissonOrderedSampledAnchorProfiles x i.2 i.1)))
    (hMarks : ∀ m j, ((x m).2 j).2 ∈ Icc (0 : ℝ) 1) :
    (circlePoissonConfiguration x).measure = Measure.sum (fun i : Bool × ℕ ↦
      Measure.dirac (i.1, (nearestMarkedPoint x i.2).1, circleZeroProfileMark,
        (↑(nearestMarkedPoint x i.2).2 : UnitAddCircle))) := by
  let F (p : SampledAnchorProfilePoint) := attachAnchorDisplacement (0, p)
  let Q := attachAnchorDisplacementObservation (0, sampledAnchorProfileConfiguration x)
  have hF : Measurable F := (isProperMap_attachAnchorDisplacement 0).continuous.measurable
  have hQ : Q.measure = Measure.sum (fun i : Bool × ℕ ↦
      Measure.dirac (F (i.1, poissonOrderedSampledAnchorProfiles x i.2 i.1))) := by
    change (sampledAnchorProfileAtoms x).map F = _
    rw [hAtoms, Measure.map_sum hF.aemeasurable]
    simp_rw [Measure.map_dirac' hF]
  have hSupport : ∀ᵐ y ∂Q.measure, y.1.2.1.2 ∈ Icc (0 : ℝ) 1 := by
    rw [hQ]
    refine Measure.ae_sum_iff.mpr fun i ↦ ?_
    rw [ae_dirac_eq, Filter.eventually_pure]
    exact hMarks _ _
  let hG := continuous_circleRelativeAnchorPoint.measurable
  change (circleRelativeAnchorVagueObservation Q).measure = _
  rw [circleRelativeAnchorVagueObservation_measure_eq Q hSupport, hQ, Measure.map_sum hG.aemeasurable]
  simp_rw [Measure.map_dirac' hG]
  congr 1
  funext i
  change Measure.dirac (i.1, (nearestMarkedPoint x i.2).1, circleZeroProfileMark,
    (↑((nearestMarkedPoint x i.2).2 - 0) : UnitAddCircle)) = _
  rw [sub_zero]

theorem poissonCircleOffsetConfiguration_measure_eq_sum (r : ℕ) (p : PoissonCircleOffsetInputs r)
    (hRank : ∀ j, PlanarPoissonSample.isRadialRankedLabel p.1 j (PlanarPoissonSample.radialLabel p.1 j))
    (hRange : range (PlanarPoissonSample.radialLabel p.1) = {q | q.2 < (p.1 q.1).1}) :
    (poissonCircleOffsetConfiguration r p).measure = Measure.sum (fun i : Bool × ℕ ↦
      Measure.dirac (i.1, PlanarPoissonSample.radialSpectralPoint p.1 i.2, circleZeroProfileMark,
        circleOffsetAtRank r p.2 i.2)) := by
  let x := markPoissonStateByCircleOffsets r p
  have hI : Injective (PlanarPoissonSample.radialLabel p.1) :=
    fun i j h ↦ (hRank i).2.symm.trans (h ▸ (hRank j).2)
  have hAtoms := MarkedPoissonSample.sampledAnchorProfileAtoms_eq_sum_radial x hI hRange
  change (circlePoissonConfiguration x).measure = _
  rw [MarkedPoissonSample.circlePoissonConfiguration_measure_eq_sum x hAtoms
    (fun m j ↦ circleOffsetRepresentative_mem _)]
  congr 1
  funext i
  change Measure.dirac (i.1, PlanarPoissonSample.radialSpectralPoint p.1 i.2, circleZeroProfileMark,
    (↑(circleOffsetRepresentative (circleOffsetAtRank r p.2
      (PlanarPoissonSample.radialLabelRank p.1 (PlanarPoissonSample.radialLabel p.1 i.2)))) : UnitAddCircle)) = _
  rw [coe_circleOffsetRepresentative, (hRank i.2).2]

namespace MarkedPoissonSample

def nearestCircleOffsetInputs (r : ℕ) (x : State) : PoissonCircleOffsetInputs r :=
  (forgetLocations x, (naturalReferenceAndOffsets r (nearestLocationMarks x)).2)

theorem measurable_nearestCircleOffsetInputs (r : ℕ) : Measurable (nearestCircleOffsetInputs r) :=
  measurable_forgetLocations.prodMk (measurable_snd.comp ((continuous_naturalReferenceAndOffsets r).measurable.comp
    ((measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
      (measurable_forgetLocations.prodMk measurable_locationArray))))

theorem ae_circleRelativeAnchorVague_eq_offsetConfiguration (r : ℕ) (ref : Bool) :
    ∀ᵐ x ∂law, (circleRelativeAnchorJointObservation r ref (poissonSampledAnchorProfileJointObservation x)).2 =
      poissonCircleOffsetConfiguration r (nearestCircleOffsetInputs r x) := by
  have lift {q : PlanarPoissonSample.State → Prop} (hq : ∀ᵐ p ∂PlanarPoissonSample.law, q p) :
      ∀ᵐ x ∂law, q (forgetLocations x) :=
    ae_of_ae_map measurable_forgetLocations.aemeasurable (map_law_forgetLocations.symm ▸ hq)
  filter_upwards [ae_circleRelativeAnchorVague_eq_sum r ref, lift PlanarPoissonSample.ae_radialLabel_ranked,
    lift PlanarPoissonSample.ae_radialLabel_strictMono_and_range] with x hx hRank hRange
  apply ext_measure
  change (circleRelativeAnchorVagueObservation
    (relativeSampledAnchorJointObservation r ref (poissonSampledAnchorProfileJointObservation x)).2).measure = _
  rw [hx, poissonCircleOffsetConfiguration_measure_eq_sum r _ hRank hRange.2]
  congr 1
  funext i
  change Measure.dirac (i.1, (nearestMarkedPoint x i.2).1, circleZeroProfileMark,
    (↑(nearestLocationMarks x i.2 - nearestLocationMarks x r) : UnitAddCircle)) =
    Measure.dirac (i.1, (nearestMarkedPoint x i.2).1, circleZeroProfileMark,
      circleOffsetAtRank r (naturalReferenceAndOffsets r (nearestLocationMarks x)).2 i.2)
  by_cases hi : i.2 = r
  · simp [hi, circleOffsetAtRank]
  · simp [circleOffsetAtRank, hi, naturalReferenceAndOffsets]


theorem map_law_circleRelativeAnchorVague_reference_product (r : ℕ) (ref : Bool) :
    law.map (fun x ↦ ((nearestMarkedPoint x r).2,
      (circleRelativeAnchorJointObservation r ref (poissonSampledAnchorProfileJointObservation x)).2)) =
      uniformBlockLocationLaw.prod ((poissonCircleOffsetProduct r).map (poissonCircleOffsetConfiguration r)) := by
  let K := Measure.infinitePi (fun _ : OtherNaturalRanks r ↦ (volume : Measure UnitAddCircle))
  let G (p : PoissonRelativeAnchorInputs r) := (p.2.1, (p.1, p.2.2))
  let F (x : State) := (forgetLocations x, naturalReferenceAndOffsets r (nearestLocationMarks x))
  let M := poissonCircleOffsetConfiguration r
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have : IsProbabilityMeasure K := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have : IsProbabilityMeasure (poissonCircleOffsetProduct r) :=
    inferInstanceAs (IsProbabilityMeasure (PlanarPoissonSample.law.prod K))
  have hMap : law.map F = poissonRelativeAnchorProduct r := map_law_poissonRelativeReferenceAndOffsets r
  have hG : MeasurePreserving G (poissonRelativeAnchorProduct r) (uniformBlockLocationLaw.prod (poissonCircleOffsetProduct r)) := by
    have h₁ := (measurePreserving_prodAssoc PlanarPoissonSample.law uniformBlockLocationLaw K).symm MeasurableEquiv.prodAssoc
    have h₂ := (Measure.measurePreserving_swap (μ := PlanarPoissonSample.law) (ν := uniformBlockLocationLaw)).prod
      (MeasurePreserving.id K)
    have h₃ := measurePreserving_prodAssoc uniformBlockLocationLaw PlanarPoissonSample.law K
    exact h₃.comp (h₂.comp h₁)
  have hF : Measurable F := measurable_forgetLocations.prodMk
    ((continuous_naturalReferenceAndOffsets r).measurable.comp
      ((measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
        (measurable_forgetLocations.prodMk measurable_locationArray)))
  have hM : Measurable M := measurable_poissonCircleOffsetConfiguration r
  have hAe := ae_circleRelativeAnchorVague_eq_offsetConfiguration r ref
  have hEq : (fun x ↦ ((nearestMarkedPoint x r).2,
      (circleRelativeAnchorJointObservation r ref (poissonSampledAnchorProfileJointObservation x)).2)) =ᵐ[law]
        (Prod.map id M) ∘ G ∘ F := hAe.mono fun x hx ↦ Prod.ext rfl hx
  rw [Measure.map_congr hEq, ← Measure.map_map (measurable_id.prodMap hM) (hG.measurable.comp hF),
    ← Measure.map_map hG.measurable hF, hMap, hG.map_eq,
    ← Measure.map_prod_map _ _ measurable_id hM, Measure.map_id]

end MarkedPoissonSample

end NHBandPoisson
