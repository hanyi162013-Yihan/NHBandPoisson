module

public import NHBandPoisson.CrossoverStationaryTranslation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod

/-! The Hilbert-space average equals the pointwise area average
of translated observables. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {μ : Measure PlanarVagueMeasure}

theorem measurePreserving_crossoverStationaryTranslation_prod [IsFiniteMeasure μ]
    (area : Measure ℂ) (hμ : ∀ a : ℂ,μ.map (PlanarVagueMeasure.translate a)=μ) :
    MeasurePreserving (fun x : ℂ × PlanarVagueMeasure ↦ (x.1,x.2.translate x.1))
      (area.prod μ) (area.prod μ) := by
  let T (x : ℂ × PlanarVagueMeasure) := (x.1,x.2.translate x.1)
  have hT : Measurable T :=
    (continuous_fst.prodMk (PlanarVagueMeasure.continuous_translate_joint.comp continuous_swap)).measurable
  refine ⟨hT,?_⟩
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hT,
    lintegral_prod (fun x ↦ g (T x)) (hg.comp hT).aemeasurable,lintegral_prod g hg.aemeasurable]
  apply lintegral_congr
  intro a
  have hPres : MeasurePreserving (PlanarVagueMeasure.translate a) μ μ :=
    ⟨(PlanarVagueMeasure.continuous_translate_fixed a).measurable,hμ a⟩
  exact hPres.lintegral_comp (hg.comp (measurable_const.prodMk measurable_id))

set_option maxHeartbeats 4500000 in
theorem integral_crossoverStationaryTranslation_eq_toLp
    [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (area : Measure ℂ) [IsFiniteMeasure area]
    (hμ : ∀ a : ℂ,μ.map (PlanarVagueMeasure.translate a)=μ)
    (Z : PlanarVagueMeasure→ℝ) (hZ : MemLp Z 2 μ)
    (hAverage : MemLp (fun p ↦ ∫ a,Z (p.translate a) ∂area) 2 μ) :
    (∫ a,crossoverStationaryTranslation μ hμ a (hZ.toLp Z) ∂area)=
      hAverage.toLp (fun p ↦ ∫ a,Z (p.translate a) ∂area) := by
  let X := hZ.toLp Z
  let U (a : ℂ) := crossoverStationaryTranslation μ hμ a
  let S (p : PlanarVagueMeasure) := ∫ a,Z (p.translate a) ∂area
  have hCont : Continuous (fun a ↦ U a X) := continuous_crossoverStationaryTranslation hμ X
  have hA : Integrable (fun a ↦ U a X) area := by
    refine Integrable.of_bound hCont.stronglyMeasurable.aestronglyMeasurable ‖X‖ ?_
    exact ae_of_all _ fun a ↦ by
      simpa only [one_mul] using (U a).le_of_opNorm_le (crossoverStationaryTranslation_norm_le hμ a) X
  apply ext_inner_left ℝ
  intro Y
  let f (p : ℂ × PlanarVagueMeasure) := Y p.2*Z (p.2.translate p.1)
  have hY : MemLp (fun p : ℂ × PlanarVagueMeasure ↦ Y p.2) 2 (area.prod μ) :=
    (Lp.memLp Y).comp_snd area
  have hZ' : MemLp (fun p : ℂ × PlanarVagueMeasure ↦ Z (p.2.translate p.1)) 2 (area.prod μ) :=
    (hZ.comp_snd area).comp_measurePreserving (measurePreserving_crossoverStationaryTranslation_prod area hμ)
  have hf : Integrable f (area.prod μ) := hY.integrable_mul hZ'
  have hEval (a : ℂ) : inner ℝ Y (U a X)=∫ p,f (a,p) ∂μ := by
    have hPres : MeasurePreserving (PlanarVagueMeasure.translate a) μ μ :=
      ⟨(PlanarVagueMeasure.continuous_translate_fixed a).measurable,hμ a⟩
    have hUZ : (U a X : PlanarVagueMeasure→ℝ)=ᵐ[μ] fun p ↦ Z (p.translate a) :=
      (Lp.coeFn_compMeasurePreserving X hPres).trans
        (hPres.quasiMeasurePreserving.ae_eq_comp hZ.coeFn_toLp)
    rw [L2.inner_def]
    simp only [Real.inner_apply]
    apply integral_congr_ae
    filter_upwards [hUZ] with p hp
    change Y p*(U a X) p=Y p*Z (p.translate a)
    rw [hp]
  let L : Lp ℝ 2 μ→L[ℝ] ℝ := innerSL ℝ Y
  change L (∫ a,U a X ∂area)=inner ℝ Y (hAverage.toLp S)
  rw [← L.integral_comp_comm hA]
  change (∫ a,inner ℝ Y (U a X) ∂area)=_
  simp_rw [hEval]
  rw [integral_integral_swap (f:=fun a p ↦ f (a,p)) hf,L2.inner_def]
  simp only [f,Real.inner_apply,integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hAverage.coeFn_toLp] with p hp
  change Y p*S p=Y p*(hAverage.toLp S) p
  rw [hp]

end NHBandPoisson
