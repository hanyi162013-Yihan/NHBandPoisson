module

public import NHBandPoisson.PlanarVagueSecondCountable
public import NHBandPoisson.PlanarPoissonIndependentRestrictions

/-! Borel sets of vague measures are determined by measurable
evaluations of the underlying measures. Restriction to a Borel
set is therefore measurable in the vague configuration space. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology CompactlySupported ENNReal

namespace NHBandPoisson.PlanarVagueMeasure

theorem borel_eq_comap_vagueCoordinates :
    borel PlanarVagueMeasure = (inferInstance : MeasurableSpace (VagueTestIndex→ℝ)).comap vagueCoordinates := by
  rw [isInducing_vagueCoordinates.eq_induced,borel_comap,← BorelSpace.measurable_eq (α:=VagueTestIndex→ℝ)]

theorem measurable_iff_vagueCoordinates {Ω : Type*} [MeasurableSpace Ω] {X : Ω→PlanarVagueMeasure} :
    Measurable X ↔ Measurable (vagueCoordinates ∘ X) := by
  refine ⟨fun h ↦ continuous_vagueCoordinates.measurable.comp h,fun h ↦ ?_⟩
  apply Measurable.of_comap_le
  change (borel PlanarVagueMeasure).comap X ≤ _
  rw [borel_eq_comap_vagueCoordinates,MeasurableSpace.comap_comp]
  exact h.comap_le

def measureTestIntegral (f : C_c(ℂ,ℝ)) (μ : Measure ℂ) : ℝ :=
  (∫⁻ z,ENNReal.ofReal (f z) ∂μ).toReal - (∫⁻ z,ENNReal.ofReal (-f z) ∂μ).toReal

theorem measurable_measureTestIntegral (f : C_c(ℂ,ℝ)) : Measurable (measureTestIntegral f) :=
  ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp f.continuous.measurable)).ennreal_toReal).sub
    ((Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp f.continuous.measurable.neg)).ennreal_toReal)

theorem measureTestIntegral_eq (f : C_c(ℂ,ℝ)) (p : PlanarVagueMeasure) :
    measureTestIntegral f p.measure = testIntegral f p :=
  (integral_eq_lintegral_pos_part_sub_lintegral_neg_part f.integrable).symm

theorem measurable_of_measurable_measure {Ω : Type*} [MeasurableSpace Ω] {X : Ω→PlanarVagueMeasure}
    (h : Measurable (measure ∘ X)) : Measurable X := by
  apply measurable_iff_vagueCoordinates.mpr
  apply Measurable.of_eval
  intro i
  let f := rationalPlanarVagueTest i.1 i.2
  have hF := (measurable_measureTestIntegral f).comp h
  have he : measureTestIntegral f ∘ measure ∘ X = (fun x ↦ (vagueCoordinates ∘ X) x i) :=
    funext fun x ↦ measureTestIntegral_eq f (X x)
  rwa [he] at hF

/-- Restrict a locally finite measure to an arbitrary set. For a
Borel set this operation is measurable in the vague topology. -/
def restrict (p : PlanarVagueMeasure) (B : Set ℂ) : PlanarVagueMeasure :=
  ⟨p.measure.restrict B,inferInstance⟩

theorem measurable_restrict {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (fun p : PlanarVagueMeasure ↦ p.restrict B) :=
  measurable_of_measurable_measure (measurable_measure_restrict hB)

end NHBandPoisson.PlanarVagueMeasure
