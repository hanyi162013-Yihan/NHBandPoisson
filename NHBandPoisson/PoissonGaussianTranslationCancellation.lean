module

public import NHBandPoisson.CircularGaussianTranslationUniqueness
public import NHBandPoisson.PoissonRemoveSmallTraceShift
public import NHBandPoisson.PlanarVaguePolish
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Independent circular Gaussian translation can be cancelled when its
output is the translation-invariant unit planar Poisson law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace NHBandPoisson

theorem PlanarVagueMeasure.translate_translate (a b : ℂ) (p : PlanarVagueMeasure) :
    PlanarVagueMeasure.translate a (PlanarVagueMeasure.translate b p) =
      PlanarVagueMeasure.translate (a+b) p := by
  apply PlanarVagueMeasure.ext_measure
  change (p.measure.map (fun z : ℂ ↦ z-b)).map (fun z : ℂ ↦ z-a) =
    p.measure.map (fun z : ℂ ↦ z-(a+b))
  have ha : Measurable (fun z : ℂ ↦ z-a) := measurable_id.sub_const a
  have hb : Measurable (fun z : ℂ ↦ z-b) := measurable_id.sub_const b
  rw [Measure.map_map ha hb]
  congr 1
  funext z
  change z-b-a = z-(a+b)
  abel

def circularGaussianProbability (σ : ℝ≥0) : ProbabilityMeasure ℂ :=
  ⟨circularGaussian σ, inferInstance⟩

def randomlyTranslatedPlanarLaw (D : ProbabilityMeasure ℂ) (P : ProbabilityMeasure PlanarVagueMeasure) :
    ProbabilityMeasure PlanarVagueMeasure :=
  (D.prod P).map (fun p ↦ PlanarVagueMeasure.translate p.1 p.2)

theorem continuous_randomlyTranslatedPlanarLaw :
    Continuous (fun p : ProbabilityMeasure ℂ × ProbabilityMeasure PlanarVagueMeasure ↦
      randomlyTranslatedPlanarLaw p.1 p.2) :=
  (ProbabilityMeasure.continuous_map (PlanarVagueMeasure.continuous_translate_joint.comp continuous_swap)).comp
    ProbabilityMeasure.continuous_prod

@[simp] theorem circularGaussian_zero : circularGaussian 0 = Measure.dirac 0 := by
  unfold circularGaussian
  rw [gaussianReal_zero_var, Measure.dirac_prod_dirac,
    Measure.map_dirac' Complex.equivRealProdCLM.symm.continuous.measurable]
  exact congrArg Measure.dirac (map_zero Complex.equivRealProdCLM.symm)

set_option maxHeartbeats 3700000 in
theorem eq_unitPlanarPoissonLaw_of_gaussian_translation
    (σ : ℝ≥0) (P : ProbabilityMeasure PlanarVagueMeasure)
    (hLaw : randomlyTranslatedPlanarLaw (circularGaussianProbability σ) P = unitPlanarPoissonLaw) :
    P = unitPlanarPoissonLaw := by
  by_cases hσ : σ = 0
  · subst σ
    have hP : randomlyTranslatedPlanarLaw (circularGaussianProbability 0) P = P := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((circularGaussian 0).prod (P : Measure PlanarVagueMeasure)).map
        (fun p ↦ PlanarVagueMeasure.translate p.1 p.2) = _
      have hT : Measurable (fun p : ℂ × PlanarVagueMeasure ↦ PlanarVagueMeasure.translate p.1 p.2) :=
        (PlanarVagueMeasure.continuous_translate_joint.comp continuous_swap).measurable
      have hJ : Measurable (Prod.mk (0:ℂ) : PlanarVagueMeasure → ℂ × PlanarVagueMeasure) :=
        measurable_const.prodMk measurable_id
      rw [circularGaussian_zero, Measure.dirac_prod, Measure.map_map hT hJ,
        show (fun p : ℂ × PlanarVagueMeasure ↦ PlanarVagueMeasure.translate p.1 p.2) ∘
          Prod.mk 0 = id from funext PlanarVagueMeasure.translate_zero, Measure.map_id]
    exact hP.symm.trans hLaw
  have hR : (P : Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen := by
    simpa only [Measure.map_id] using PlanarVagueMeasure.innerRegular_map_continuous
      (P : Measure PlanarVagueMeasure) continuous_id
  apply PlanarVagueMeasure.probabilityMeasure_eq_of_laplace_of_innerRegular hR unitPlanarPoissonLaw_innerRegular
  intro f
  let H (p : PlanarVagueMeasure) := (PlanarVagueMeasure.laplace p f : ℝ)
  let g (a : ℂ) := ∫ p,H (PlanarVagueMeasure.translate a p) ∂P
  let c := ∫ p,H p ∂unitPlanarPoissonLaw
  have hH : Continuous H := continuous_subtype_val.comp
    ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
  have hB (p : PlanarVagueMeasure) : 0 ≤ H p ∧ H p ≤ 1 := (PlanarVagueMeasure.laplace p f).property
  have hI (a : ℂ) : Integrable (fun p ↦ H (PlanarVagueMeasure.translate a p)) P :=
    Integrable.of_bound (hH.comp (PlanarVagueMeasure.continuous_translate_fixed a)).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hB _).1]; exact (hB _).2)
  have hg : Continuous g := continuous_of_dominated (bound := fun _ ↦ (1:ℝ))
    (fun a ↦ (hI a).aestronglyMeasurable)
    (fun a ↦ Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hB _).1]; exact (hB _).2)
    (integrable_const _) (Eventually.of_forall fun p ↦
      hH.comp (PlanarVagueMeasure.continuous_translate_joint.comp (continuous_const.prodMk continuous_id)))
  have hgB (a : ℂ) : 0 ≤ g a ∧ g a ≤ 1 := by
    refine ⟨integral_nonneg (fun _ ↦ (hB _).1), ?_⟩
    have h := integral_mono (hI a) (integrable_const (1:ℝ)) (fun _ ↦ (hB _).2)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hMean (a : ℂ) : (∫ t,g (t+a) ∂circularGaussian σ) = c := by
    let T (p : ℂ × PlanarVagueMeasure) := PlanarVagueMeasure.translate p.1 p.2
    let J := PlanarVagueMeasure.translate a
    have hT : Continuous T := PlanarVagueMeasure.continuous_translate_joint.comp continuous_swap
    have hJ : Continuous J := PlanarVagueMeasure.continuous_translate_fixed a
    have hLA : (randomlyTranslatedPlanarLaw (circularGaussianProbability σ) P).map J =
        unitPlanarPoissonLaw := by
      rw [hLaw]
      exact unitPlanarPoissonLaw_map_translate a
    have hμ : (((circularGaussian σ).prod (P : Measure PlanarVagueMeasure)).map T).map J =
        (unitPlanarPoissonLaw : Measure PlanarVagueMeasure) :=
      congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P : Measure PlanarVagueMeasure)) hLA
    have hI' : Integrable (fun p : ℂ × PlanarVagueMeasure ↦ H (J (T p)))
        ((circularGaussian σ).prod (P : Measure PlanarVagueMeasure)) :=
      Integrable.of_bound (hH.comp (hJ.comp hT)).aestronglyMeasurable 1
        (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hB _).1]; exact (hB _).2)
    unfold c
    rw [← hμ, integral_map hJ.measurable.aemeasurable hH.aestronglyMeasurable]
    change _ = ∫ p, (H ∘ J) p ∂((circularGaussian σ).prod (P : Measure PlanarVagueMeasure)).map T
    rw [integral_map hT.measurable.aemeasurable (hH.comp hJ).aestronglyMeasurable]
    change _ = ∫ p, H (J (T p)) ∂(circularGaussian σ).prod (P : Measure PlanarVagueMeasure)
    rw [integral_prod _ hI']
    apply integral_congr_ae
    exact Eventually.of_forall fun t ↦ integral_congr_ae (Eventually.of_forall fun p ↦ by
      change H (PlanarVagueMeasure.translate (t+a) p) =
        H (PlanarVagueMeasure.translate a (PlanarVagueMeasure.translate t p))
      rw [PlanarVagueMeasure.translate_translate,add_comm a t])
  have hgEq := eq_const_of_integral_circularGaussian_translate_eq (pos_iff_ne_zero.mpr hσ) hg hgB hMean
  simpa only [g,PlanarVagueMeasure.translate_zero] using congrFun hgEq 0

end NHBandPoisson

