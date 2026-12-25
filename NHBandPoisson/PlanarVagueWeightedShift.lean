module

public import NHBandPoisson.PlanarVagueMeasureEmbedding
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Multiplying by a continuous compactly supported weight and
translating the resulting measure is continuous for vague convergence. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology CompactlySupported ENNReal

namespace NHBandPoisson.PlanarVagueMeasure

theorem isFiniteMeasure_withDensity_compactWeight (p : PlanarVagueMeasure)
    (χ : PlanarLaplaceTest) :
    IsFiniteMeasure (p.measure.withDensity (fun z ↦ ENNReal.ofReal (χ.val z))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ χ.property)).mp χ.val.integrable.2

/-- Weight the measure at its original locations and then subtract
the specified translation from the locations. -/
def weightedShift (χ : PlanarLaplaceTest) (a : ℂ) (p : PlanarVagueMeasure) : PlanarVagueMeasure :=
  let : IsFiniteMeasure (p.measure.withDensity (fun z ↦ ENNReal.ofReal (χ.val z))) :=
    isFiniteMeasure_withDensity_compactWeight p χ
  ⟨(p.measure.withDensity (fun z ↦ ENNReal.ofReal (χ.val z))).map (fun z ↦ z-a),inferInstance⟩

theorem continuous_weightedShift (χ : PlanarLaplaceTest) (a : ℂ) : Continuous (weightedShift χ a) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  let χf : C_c(ℂ,ℝ) :=
    ⟨⟨fun z ↦ χ.val z*f (z-a),χ.val.continuous.mul
      (f.continuous.comp (continuous_id.sub continuous_const))⟩,χ.val.hasCompactSupport.mul_right⟩
  have he : testIntegral f ∘ weightedShift χ a = testIntegral χf := by
    funext p
    have hm : Measurable (fun z : ℂ ↦ ENNReal.ofReal (χ.val z)) :=
      ENNReal.measurable_ofReal.comp χ.val.continuous.measurable
    have hs : Measurable (fun z : ℂ ↦ z-a) := measurable_id.sub_const a
    change (∫ z,f z ∂((p.measure.withDensity (fun z ↦ ENNReal.ofReal (χ.val z))).map (fun z ↦ z-a))) =
      ∫ z,χ.val z*f (z-a) ∂p.measure
    rw [integral_map (f:=fun z : ℂ ↦ f z) hs.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
        (fun z ↦ f (z-a))]
    simp_rw [ENNReal.toReal_ofReal (χ.property _),smul_eq_mul]
  rw [he]
  exact continuous_testIntegral χf

theorem measure_weightedShift (χ : PlanarLaplaceTest) (a : ℂ) (p : PlanarVagueMeasure) :
    (weightedShift χ a p).measure =
      (p.measure.withDensity (fun z ↦ ENNReal.ofReal (χ.val z))).map (fun z ↦ z-a) := rfl

theorem withDensity_map_add_eq_of_weight_one
    {μ : Measure ℂ} {B : Set ℂ} (hB : MeasurableSet B) (a : ℂ)
    {χ : ℂ→ℝ≥0∞} (hχ : Measurable χ) (hOne : ∀ z∈B,χ (z+a)=1) :
    (((μ.restrict B).map (fun z ↦ z+a)).withDensity χ).map (fun z ↦ z-a) = μ.restrict B := by
  have hAdd : Measurable (fun z : ℂ ↦ z+a) := measurable_id.add_const a
  have hSub : Measurable (fun z : ℂ ↦ z-a) := measurable_id.sub_const a
  have hAE : χ =ᵐ[(μ.restrict B).map (fun z ↦ z+a)] 1 := by
    apply (ae_map_iff hAdd.aemeasurable (measurableSet_eq_fun hχ measurable_const)).mpr
    filter_upwards [ae_restrict_mem (μ:=μ) hB] with z hz
    exact hOne z hz
  rw [withDensity_congr_ae hAE,withDensity_one,Measure.map_map hSub hAdd]
  convert Measure.map_id using 2
  funext z
  exact add_sub_cancel_right z a

theorem withDensity_map_add_eq_zero_of_weight_zero
    {μ : Measure ℂ} {B : Set ℂ} (hB : MeasurableSet B) (a : ℂ)
    {χ : ℂ→ℝ≥0∞} (hχ : Measurable χ) (hZero : ∀ z∈B,χ (z+a)=0) :
    ((μ.restrict B).map (fun z ↦ z+a)).withDensity χ = 0 := by
  have hAdd : Measurable (fun z : ℂ ↦ z+a) := measurable_id.add_const a
  have hAE : χ =ᵐ[(μ.restrict B).map (fun z ↦ z+a)] 0 := by
    apply (ae_map_iff hAdd.aemeasurable (measurableSet_eq_fun hχ measurable_const)).mpr
    filter_upwards [ae_restrict_mem (μ:=μ) hB] with z hz
    exact hZero z hz
  rw [withDensity_congr_ae hAE,withDensity_zero]

end NHBandPoisson.PlanarVagueMeasure
