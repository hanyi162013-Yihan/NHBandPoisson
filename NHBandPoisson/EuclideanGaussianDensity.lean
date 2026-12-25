module

public import NHBandPoisson.NondegenerateGaussianDensity
public import NHBandPoisson.PeriodicCenteredEigenlineLaw
public import Mathlib.MeasureTheory.Integral.Pi

/-! The product formula for Gaussian densities, expressed on
Euclidean coordinates with Lebesgue measure. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

theorem pi_withDensity_ofReal_product {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, X i → ℝ) (hI : ∀ i, Integrable (f i) (μ i)) (hN : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i ↦ (μ i).withDensity (fun x ↦ ENNReal.ofReal (f i x))) =
      (Measure.pi μ).withDensity (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) := by
  let _ (i : I) : IsFiniteMeasure ((μ i).withDensity (fun x ↦ ENNReal.ofReal (f i x))) :=
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal (hI i) (ae_of_all _ (hN i))]
      exact ENNReal.ofReal_ne_top)
  apply Measure.pi_eq
  intro U hU
  rw [withDensity_apply _ (.univ_pi hU),Measure.restrict_pi_pi]
  let ν (i : I) := (μ i).restrict (U i)
  have hI' (i : I) : Integrable (f i) (ν i) := (hI i).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hI')
      (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ hN i (x i)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (hN i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [ofReal_integral_eq_lintegral_ofReal (hI' i) (ae_of_all _ (hN i)),withDensity_apply _ (hU i)]

theorem stdGaussian_euclidean_eq_withDensity {I : Type*} [Fintype I] :
    let C := (Real.sqrt (2*Real.pi))⁻¹ ^ Fintype.card I
    stdGaussian (EuclideanSpace ℝ I) = volume.withDensity
      (fun x ↦ ENNReal.ofReal (C*Real.exp (-(∑ i, x i^2)/2))) := by
  intro C
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  let w (x : EuclideanSpace ℝ I) := ENNReal.ofReal (C*Real.exp (-(∑ i, x i^2)/2))
  have hw : Measurable w := by unfold w; fun_prop
  have hV : MeasurePreserving e (volume : Measure (I → ℝ)) volume :=
    PiLp.volume_preserving_toLp I
  have hP := pi_withDensity_ofReal_product (fun _ : I ↦ (volume : Measure ℝ))
    (fun _ ↦ gaussianPDFReal 0 1)
    (fun _ ↦ integrable_gaussianPDFReal 0 1) (fun _ ↦ gaussianPDFReal_nonneg 0 1)
  rw [← map_pi_eq_stdGaussian]
  simp_rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at ⊢
  change (Measure.pi (fun _ : I ↦ volume.withDensity
    (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)))).map e = volume.withDensity w
  rw [hP,← volume_pi]
  have hEq : (fun x : I → ℝ ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) =
      w ∘ e := by
    funext x
    change ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) =
      ENNReal.ofReal (C*Real.exp (-(∑ i, x i^2)/2))
    congr 1
    simp only [gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,← Real.exp_sum,← Finset.sum_div,← Finset.sum_neg_distrib,C]
  rw [hEq,map_withDensity_comp_of_measurePreserving hV hw]

end NHBandPoisson
