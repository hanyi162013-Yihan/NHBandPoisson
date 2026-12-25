module

public import NHBandPoisson.SwitchBridgeEnergyOmittedAndGaussianAbsoluteMoments

/-! The first four ordinary central moments of the Gaussian remainder
follow by translation to zero and reflection symmetry. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace NHBandPoisson

theorem gaussianReal_centered_ordinary_moments (m : ℝ) (v : ℝ≥0) :
    let μ := gaussianReal m v
    Integrable (fun x ↦ (x-m)^4) μ ∧
      (∫ x, x-m ∂μ) = 0 ∧
      (∫ x, (x-m)^2 ∂μ) = (v:ℝ) ∧
      (∫ x, (x-m)^3 ∂μ) = 0 ∧
      (∫ x, (x-m)^4 ∂μ) = 3*(v:ℝ)^2 := by
  intro μ
  let ν := gaussianReal 0 v
  let X (x : ℝ) := x-m
  have hX : Measurable X := measurable_id.sub_const _
  have hMap : μ.map X = ν := by
    change (gaussianReal m v).map (fun x ↦ x-m) = _
    rw [gaussianReal_map_sub_const,sub_self]
  have hMP : MeasurePreserving X μ ν := ⟨hX,hMap⟩
  have hLin {f : ℝ → ℝ} (hf : Measurable f) :
      (∫ x, f (X x) ∂μ) = ∫ y, f y ∂ν := by
    rw [← integral_map hX.aemeasurable hf.aestronglyMeasurable,hMap]
  have hV : (∫ x, x^2 ∂ν) = (v:ℝ) := by
    have h := variance_id_gaussianReal (μ := 0) (v := v)
    have hMean : (∫ x, id x ∂gaussianReal 0 v) = 0 := integral_id_gaussianReal
    rw [variance_eq_integral measurable_id.aemeasurable,hMean] at h
    simpa only [id_eq,sub_zero] using h
  have hCub : (∫ x, x^3 ∂ν) = 0 := by
    have hNeg : Measurable (fun x : ℝ ↦ -x) := measurable_id.neg
    have hPow : Measurable (fun x : ℝ ↦ x^3) := measurable_id.pow_const _
    have h := integral_map (μ := ν) hNeg.aemeasurable hPow.aestronglyMeasurable
    change (∫ x, x^3 ∂(gaussianReal 0 v).map (fun x : ℝ ↦ -x)) = ∫ x, (-x)^3 ∂ν at h
    rw [gaussianReal_map_neg,neg_zero] at h
    have he (x : ℝ) : (-x)^3 = -(x^3) := by ring
    simp_rw [he,integral_neg] at h
    change (∫ x, x^3 ∂ν) = -(∫ x, x^3 ∂ν) at h
    linarith
  have hI : Integrable (fun x : ℝ ↦ x^4) ν :=
    integrable_pow_of_memLp_four (memLp_id_gaussianReal 4) (le_refl _)
  refine ⟨hMP.integrable_comp_of_integrable hI,?_,?_,?_,?_⟩
  · exact (hLin (f := id) measurable_id).trans integral_id_gaussianReal
  · exact (hLin (f := fun x ↦ x^2) (measurable_id.pow_const _)).trans hV
  · exact (hLin (f := fun x ↦ x^3) (measurable_id.pow_const _)).trans hCub
  · exact (hLin (f := fun x ↦ x^4) (measurable_id.pow_const _)).trans (integral_four_gaussianReal_zero v)

end NHBandPoisson
