module

public import NHBandPoisson.PhaseLaurentMultiplier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A complex tilt is a translated centered angle law. The translation
preserves the circle's arclength measure. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace NHBandPoisson

instance instPhaseAnglePeriodPositive : Fact (0<2*Real.pi) := ⟨by positivity⟩

abbrev PhaseAngleCircle := AddCircle (2*Real.pi)

noncomputable def phaseOnAngle (θ : PhaseAngleCircle) : ℂ :=
  (θ.toCircle : ℂ)

theorem continuous_phaseOnAngle : Continuous phaseOnAngle :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

@[simp] theorem norm_phaseOnAngle (θ : PhaseAngleCircle) : ‖phaseOnAngle θ‖=1 :=
  Circle.norm_coe _

set_option backward.isDefEq.respectTransparency false in
theorem phaseOnAngle_coe (x : ℝ) : phaseOnAngle (x : PhaseAngleCircle)=phaseAtAngle x := by
  unfold phaseOnAngle phaseAtAngle
  rw [AddCircle.toCircle_apply_mk,div_self (Real.two_pi_pos.ne'),one_mul,Circle.coe_exp,mul_comm]

theorem phaseOnAngle_add (x y : PhaseAngleCircle) :
    phaseOnAngle (x+y)=phaseOnAngle x*phaseOnAngle y := by
  exact congrArg (fun z : Circle ↦ (z:ℂ)) (AddCircle.toCircle_add x y)

noncomputable def phaseTiltCenter (ξ : ℂ) : Circle :=
  if h : ξ=0 then 1 else
    ⟨conj ξ/(‖ξ‖:ℂ),mem_sphere_zero_iff_norm.2 (by
      rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg ξ),
        div_self (norm_ne_zero_iff.mpr h)])⟩

set_option backward.isDefEq.respectTransparency false in
theorem mul_phaseTiltCenter (ξ : ℂ) : ξ*(phaseTiltCenter ξ:ℂ)=(‖ξ‖:ℂ) := by
  by_cases h : ξ=0
  · simp [h]
  · have hn := norm_ne_zero_iff.mpr h
    rw [phaseTiltCenter,dite_eq_right h]
    change ξ*(conj ξ/(‖ξ‖:ℂ))=(‖ξ‖:ℂ)
    rw [← mul_div_assoc,Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_pow]
    field_simp

noncomputable def phaseTiltCoordinate (ξ : ℂ) (x : ℝ) : PhaseAngleCircle :=
  (x : PhaseAngleCircle)+(Complex.arg (phaseTiltCenter ξ:ℂ) : PhaseAngleCircle)

theorem phaseOnAngle_tiltCoordinate (ξ : ℂ) (x : ℝ) :
    phaseOnAngle (phaseTiltCoordinate ξ x)=(phaseTiltCenter ξ:ℂ)*phaseAtAngle x := by
  have hArg : phaseOnAngle (Complex.arg (phaseTiltCenter ξ:ℂ) : PhaseAngleCircle)=
      (phaseTiltCenter ξ:ℂ) := by
    rw [phaseOnAngle_coe]
    change Complex.exp (Complex.I * ((Complex.arg (phaseTiltCenter ξ:ℂ)):ℂ))=_
    rw [mul_comm,← Circle.coe_exp,Circle.exp_arg]
  rw [phaseTiltCoordinate,phaseOnAngle_add,phaseOnAngle_coe,hArg,mul_comm]

theorem measurePreserving_phaseTiltCoordinate_unweighted (ξ : ℂ) :
    MeasurePreserving (phaseTiltCoordinate ξ)
      (volume.restrict (Icc (-Real.pi) Real.pi)) (volume : Measure PhaseAngleCircle) := by
  have h := AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)
  rw [show -Real.pi+2*Real.pi=Real.pi by ring,restrict_Ioc_eq_restrict_Icc] at h
  exact (measurePreserving_add_right (volume : Measure PhaseAngleCircle)
    (Complex.arg (phaseTiltCenter ξ:ℂ) : PhaseAngleCircle)).comp h

noncomputable def tiltedCirclePhaseLaw (ξ : ℂ) : Measure PhaseAngleCircle :=
  (volume : Measure PhaseAngleCircle).withDensity
    (fun θ ↦ ENNReal.ofReal (Real.exp (ξ*phaseOnAngle θ).re/phaseAngleNormalizer ‖ξ‖))

theorem measurePreserving_phaseTiltCoordinate (ξ : ℂ) :
    MeasurePreserving (phaseTiltCoordinate ξ) (phaseAngleLaw ‖ξ‖) (tiltedCirclePhaseLaw ξ) := by
  let E := phaseTiltCoordinate ξ
  let μ := (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)
  let ν := (volume : Measure PhaseAngleCircle)
  let w (θ : PhaseAngleCircle) := ENNReal.ofReal (Real.exp (ξ*phaseOnAngle θ).re/phaseAngleNormalizer ‖ξ‖)
  have hE : MeasurePreserving E μ ν := measurePreserving_phaseTiltCoordinate_unweighted ξ
  have hw : Measurable w :=
    ((Real.continuous_exp.comp (Complex.continuous_re.comp
      (continuous_const.mul continuous_phaseOnAngle))).div_const _).measurable.ennreal_ofReal
  have hRel (x : ℝ) : w (E x)=ENNReal.ofReal (phaseAngleWeight ‖ξ‖ x/phaseAngleNormalizer ‖ξ‖) := by
    dsimp [w,E,phaseAngleWeight]
    rw [phaseOnAngle_tiltCoordinate,← mul_assoc,mul_phaseTiltCenter,Complex.mul_re]
    simp [phaseAtAngle_re]
  refine ⟨hE.measurable,?_⟩
  have hLaw : phaseAngleLaw ‖ξ‖=μ.withDensity (w ∘ E) := by
    simp only [phaseAngleLaw,Function.comp_def,hRel,μ]
  change (phaseAngleLaw ‖ξ‖).map E=ν.withDensity w
  rw [hLaw]
  ext S hS
  rw [Measure.map_apply hE.measurable hS,withDensity_apply _ (hE.measurable hS),
    withDensity_apply _ hS,← lintegral_indicator (hE.measurable hS),← lintegral_indicator hS,
    ← hE.lintegral_comp (hw.indicator hS)]
  apply lintegral_congr
  intro x
  by_cases hx : E x∈S
  · rw [indicator_of_mem (show x∈E ⁻¹' S from hx),indicator_of_mem hx]
    rfl
  · rw [indicator_of_notMem (show x∉E ⁻¹' S from hx),indicator_of_notMem hx]

instance instTiltedCirclePhaseLawProbability (ξ : ℂ) : IsProbabilityMeasure (tiltedCirclePhaseLaw ξ) := by
  haveI := isProbabilityMeasure_phaseAngleLaw ‖ξ‖
  rw [← (measurePreserving_phaseTiltCoordinate ξ).map_eq]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurePreserving_phaseTiltCoordinate ξ).measurable.aemeasurable).mpr inferInstance

end NHBandPoisson
