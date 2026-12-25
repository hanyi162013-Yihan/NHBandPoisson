module

public import NHBandPoisson.PoissonExplicitSwitchDisplacementLaw
public import NHBandPoisson.PoissonNearestGapFractionLaw

/-! The two displacements at a stationary switch share a positive radius.
This radius is independent of the ordered angles. -/

@[expose] public section

noncomputable section

open Function MeasureTheory

namespace NHBandPoisson.PlanarPoissonSample

def centeredSwitchPolarPair (p : ℝ × (ℝ × ℝ)) : ℂ × ℂ :=
  (Complex.polarCoord.symm (p.1,p.2.1),Complex.polarCoord.symm (p.1,p.2.2))

theorem continuous_centeredSwitchPolarPair : Continuous centeredSwitchPolarPair := by
  unfold centeredSwitchPolarPair
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

theorem map_nearestGapAngularLaw_angles :
    nearestGapAngularLaw.map (Prod.fst ∘ nearestGapAngleFraction) = nearestGapAnglePairLaw := by
  rw [← Measure.map_map measurable_fst measurable_nearestGapAngleFraction,
    map_nearestGapAngularLaw_angleFraction,Measure.map_fst_prod,measure_univ,one_smul]

theorem nearestPairGapPoint_zero_eq_centeredSwitchPolarPair (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    nearestPairGapPoint 0 p = centeredSwitchPolarPair (p.1.1,p.1.2,p.2.2) := by
  simp only [nearestPairGapPoint,centeredSwitchPolarPair,zero_mul,add_zero]

theorem poissonCenteredSwitchMarkLaw_eq_polar :
    poissonCenteredSwitchMarkLaw =
      (nearestGapRadialLaw.prod nearestGapAnglePairLaw).map centeredSwitchPolarPair := by
  let e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)) := MeasurableEquiv.prodAssoc
  let A := Prod.fst ∘ nearestGapAngleFraction
  let E := Prod.map (id : ℝ → ℝ) A
  have hA : Measurable A := measurable_fst.comp measurable_nearestGapAngleFraction
  have hE : Measurable E := Measurable.prodMap measurable_id hA
  have hC := continuous_centeredSwitchPolarPair.measurable
  have hP := congrArg (fun q : ProbabilityMeasure (ℂ × ℂ) ↦ (q : Measure (ℂ × ℂ)))
    poissonCenteredSwitchMarkProbability_eq_gapLimit
  change poissonCenteredSwitchMarkLaw = nearestPairGapLimitLaw.map (nearestPairGapPoint 0) at hP
  rw [hP,show nearestPairGapPoint 0 = (centeredSwitchPolarPair ∘ E) ∘ e from
    funext nearestPairGapPoint_zero_eq_centeredSwitchPolarPair,
    ← Measure.map_map (hC.comp hE) e.measurable,map_nearestPairGapLimitLaw_prodAssoc,
    ← Measure.map_map hC hE,
    ← Measure.map_prod_map nearestGapRadialLaw nearestGapAngularLaw measurable_id hA,
    Measure.map_id,map_nearestGapAngularLaw_angles]

end NHBandPoisson.PlanarPoissonSample
