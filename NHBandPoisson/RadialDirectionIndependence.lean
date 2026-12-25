module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Independence.Basic

/-! A probability density that depends only on Euclidean radius splits
into independent radius and direction. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def radialUnitDirection (x : E) : E := ‖x‖⁻¹ • x

theorem measurable_radialUnitDirection : Measurable (radialUnitDirection (E:=E)) :=
  continuous_norm.measurable.inv.smul measurable_id

theorem lintegral_radial_weightedDirection_norm (μ : Measure E) [IsAddHaarMeasure μ]
    [NullSingletonClass μ] {w g : ℝ → ℝ≥0∞} {f : E → ℝ≥0∞}
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f (radialUnitDirection x)*g ‖x‖ ∂μ.withDensity (fun x ↦ w ‖x‖)) =
      (∫⁻ p : Metric.sphere (0:E) 1, f p.val ∂μ.toSphere)*
        ∫⁻ s : Ioi (0:ℝ), w s.val*g s.val ∂Measure.volumeIoiPow (Module.finrank ℝ E-1) := by
  let U := Metric.sphere (0:E) 1
  let T := Ioi (0:ℝ)
  let H := homeomorphUnitSphereProd E
  let G (p : U × T) := f p.1.val*(w p.2.val*g p.2.val)
  have hF : Measurable (fun x : E ↦ f (radialUnitDirection x)*g ‖x‖) :=
    (hf.comp measurable_radialUnitDirection).mul (hg.comp continuous_norm.measurable)
  have hW : Measurable (fun x : E ↦ w ‖x‖) := hw.comp continuous_norm.measurable
  have hG : Measurable G := (hf.comp (measurable_subtype_coe.comp measurable_fst)).mul
    ((hw.mul hg).comp (measurable_subtype_coe.comp measurable_snd))
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hF]
  simp only [Pi.mul_apply]
  conv_lhs => rw [← restrict_compl_singleton (μ := μ) (0:E),← lintegral_subtype_comap (measurableSet_singleton (0:E)).compl]
  have hEq (x : ({(0:E)}ᶜ : Set E)) :
      w ‖x.val‖*(f (radialUnitDirection x.val)*g ‖x.val‖)=G (H x) := by
    simp only [G,H,homeomorphUnitSphereProd_apply_fst_coe,homeomorphUnitSphereProd_apply_snd_coe,radialUnitDirection]
    ac_rfl
  simp_rw [hEq]
  rw [μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp hG]
  exact lintegral_prod_mul (μ := μ.toSphere) (ν := Measure.volumeIoiPow (Module.finrank ℝ E-1))
    (f := fun p : U ↦ f p.val) (g := fun r : T ↦ w r.val*g r.val)
    (hf.comp measurable_subtype_coe).aemeasurable ((hw.mul hg).comp measurable_subtype_coe).aemeasurable

theorem lintegral_radial_weightedDirection_norm_eq_mul (μ : Measure E) [IsAddHaarMeasure μ]
    [NullSingletonClass μ] {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    [IsProbabilityMeasure (μ.withDensity (fun x ↦ w ‖x‖))]
    {g : ℝ → ℝ≥0∞} {f : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    let ν := μ.withDensity (fun x ↦ w ‖x‖)
    (∫⁻ x, f (radialUnitDirection x)*g ‖x‖ ∂ν)=
      (∫⁻ x, f (radialUnitDirection x) ∂ν)*(∫⁻ x, g ‖x‖ ∂ν) := by
  let ν := μ.withDensity (fun x ↦ w ‖x‖)
  let τ := Measure.volumeIoiPow (Module.finrank ℝ E-1)
  let A := ∫⁻ p : Metric.sphere (0:E) 1, f p.val ∂μ.toSphere
  let B := ∫⁻ s : Ioi (0:ℝ), w s.val*g s.val ∂τ
  let a := μ.toSphere Set.univ
  let b := ∫⁻ s : Ioi (0:ℝ), w s.val ∂τ
  have hNorm : 1=a*b := by
    simpa only [one_mul,mul_one,lintegral_const,measure_univ] using
      (lintegral_radial_weightedDirection_norm μ hw
        (f := fun _ ↦ 1) (g := fun _ ↦ 1) measurable_const measurable_const)
  have hF : (∫⁻ x, f (radialUnitDirection x) ∂ν)=A*b := by
    simpa only [mul_one] using (lintegral_radial_weightedDirection_norm μ hw
      (g := fun _ ↦ 1) hf measurable_const)
  have hG : (∫⁻ x, g ‖x‖ ∂ν)=a*B := by
    simpa only [one_mul,lintegral_const] using (lintegral_radial_weightedDirection_norm μ hw
      (f := fun _ ↦ 1) measurable_const hg)
  change _=_
  rw [lintegral_radial_weightedDirection_norm μ hw hf hg,hF,hG]
  change A*B=(A*b)*(a*B)
  calc
    _=(A*B)*1 := (mul_one _).symm
    _=_ := by rw [hNorm]; ac_rfl

end NHBandPoisson
