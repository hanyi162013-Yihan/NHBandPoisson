module

public import NHBandPoisson.GaussianTranslationUniqueness
public import NHBandPoisson.EntryDensity

/-! Circular Gaussian smoothing is injective on bounded continuous
functions when all the translated averages are known. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

theorem eq_const_of_integral_gaussianRealPair_translate_eq
    {σ : ℝ≥0} (hσ : 0 < σ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {B c : ℝ}
    (hB : ∀ p, 0 ≤ f p ∧ f p ≤ B)
    (hMean : ∀ a b, (∫ p,f p ∂(gaussianReal a σ).prod (gaussianReal b σ)) = c) :
    f = fun _ ↦ c := by
  have hSec (x : ℝ) : Continuous (fun y : ℝ ↦ f (x,y)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hI (x b : ℝ) : Integrable (fun y ↦ f (x,y)) (gaussianReal b σ) :=
    Integrable.of_bound (hSec x).aestronglyMeasurable B
      (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hB (x,y)).1]; exact (hB (x,y)).2)
  have hAll (a b : ℝ) :
      Integrable f ((gaussianReal a σ).prod (gaussianReal b σ)) :=
    Integrable.of_bound hf.aestronglyMeasurable B
      (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hB p).1]; exact (hB p).2)
  have hMeanY (x b : ℝ) : (∫ y, f (x,y) ∂gaussianReal b σ) = c := by
    let g (v : ℝ) := ∫ y, f (v,y) ∂gaussianReal b σ
    have hg : Continuous g := continuous_of_dominated (bound := fun _ ↦ B)
      (fun v ↦ (hSec v).aestronglyMeasurable)
      (fun v ↦ Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hB (v,y)).1]; exact (hB (v,y)).2)
      (integrable_const _) (Eventually.of_forall fun y ↦ hf.comp (continuous_id.prodMk continuous_const))
    have hG (v : ℝ) : 0 ≤ g v ∧ g v ≤ B := by
      refine ⟨integral_nonneg (fun y ↦ (hB (v,y)).1), ?_⟩
      have h := integral_mono (hI v b) (integrable_const B) (fun y ↦ (hB (v,y)).2)
      simpa only [integral_const,probReal_univ,one_smul] using h
    have hGX (a : ℝ) : (∫ v,g v ∂gaussianReal a σ) = c :=
      (integral_prod f (hAll a b)).symm.trans (hMean a b)
    exact congrFun (eq_const_of_integral_gaussianReal_translate_eq hσ hg hG hGX) x
  funext p
  exact congrFun (eq_const_of_integral_gaussianReal_translate_eq hσ (hSec p.1)
    (fun y ↦ hB (p.1,y)) (hMeanY p.1)) p.2

set_option maxHeartbeats 1700000 in
theorem eq_const_of_integral_circularGaussian_translate_eq
    {σ : ℝ≥0} (hσ : 0 < σ) {f : ℂ → ℝ} (hf : Continuous f) {B c : ℝ}
    (hB : ∀ z, 0 ≤ f z ∧ f z ≤ B)
    (hMean : ∀ a, (∫ t,f (t+a) ∂circularGaussian σ) = c) :
    f = fun _ ↦ c := by
  let E := Complex.equivRealProdCLM.symm
  let G (p : ℝ × ℝ) := f (E p)
  let γ := gaussianReal 0 σ
  have hG : Continuous G := hf.comp E.continuous
  have hPair (a b : ℝ) :
      (∫ p,G p ∂(gaussianReal a σ).prod (gaussianReal b σ)) = c := by
    let addA (x : ℝ) := x+a
    let addB (x : ℝ) := x+b
    let shift := Prod.map addA addB
    have hA : Measurable addA := measurable_id.add measurable_const
    have hB' : Measurable addB := measurable_id.add measurable_const
    have hShift : Measurable shift := (hA.comp measurable_fst).prodMk (hB'.comp measurable_snd)
    have hLaw : (gaussianReal a σ).prod (gaussianReal b σ) = (γ.prod γ).map shift := by
      rw [← Measure.map_prod_map γ γ hA hB']
      simp only [γ,addA,addB,gaussianReal_map_add_const,zero_add]
    rw [hLaw,integral_map hShift.aemeasurable hG.aestronglyMeasurable]
    have H₀ : Continuous (fun t : ℂ ↦ f (t+E (a,b))) :=
      hf.comp (continuous_id.add continuous_const)
    have h := hMean (E (a,b))
    change (∫ t,f (t+E (a,b)) ∂(γ.prod γ).map E) = c at h
    rw [integral_map E.continuous.measurable.aemeasurable H₀.aestronglyMeasurable] at h
    have hAdd (p : ℝ × ℝ) : E (shift p) = E p+E (a,b) :=
      E.map_add p (a,b)
    change (∫ p,f (E (shift p)) ∂γ.prod γ) = c
    simp_rw [hAdd]
    exact h
  have hEq := eq_const_of_integral_gaussianRealPair_translate_eq hσ hG (fun p ↦ hB (E p)) hPair
  funext z
  have hz := congrFun hEq (Complex.equivRealProdCLM z)
  simpa only [G,E,ContinuousLinearEquiv.symm_apply_apply] using hz

end NHBandPoisson

