module

public import NHBandPoisson.GaussianRankOneProjection
public import NHBandPoisson.DependentRowProduct
public import NHBandPoisson.GaussianProductSquareSumBound

/-! A weighted sum of independent standard Gaussian vectors has the
standard vector law rescaled by the Euclidean norm of the weights. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators ENNReal InnerProductSpace

namespace NHBandPoisson

private theorem map_gaussianProduct_weighted_sum {J : Type*} [Fintype J] (a : J→ℝ) :
    (Measure.pi (fun _ : J ↦ gaussianReal 0 1)).map (fun x ↦ ∑ j,a j*x j) =
      (gaussianReal 0 1).map (fun x ↦ Real.sqrt (∑ j,(a j)^2)*x) := by
  let E := EuclideanSpace ℝ J
  let v : E := WithLp.toLp 2 a
  let L := innerSL ℝ v
  let S (x : J→ℝ) := ∑ j,a j*x j
  let d := ∑ j,(a j)^2
  let e := MeasurableEquiv.toLp 2 (J→ℝ)
  have hS : S=L ∘ e := by
    funext x
    change _=L (WithLp.toLp 2 x)
    simp only [S,L,innerSL_apply_apply]
    apply Finset.sum_congr rfl
    intro j _
    change a j*x j=x j*a j
    exact mul_comm _ _
  have hV : ‖v‖^2=d := EuclideanSpace.real_norm_sq_eq _
  have hd : 0≤d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change (Measure.pi (fun _ : J ↦ gaussianReal 0 1)).map S = _
  rw [hS,← Measure.map_map L.continuous.measurable e.measurable,
    show (Measure.pi (fun _ : J ↦ gaussianReal 0 1)).map e=stdGaussian E from map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal L,integral_strongDual_stdGaussian,variance_dual_stdGaussian,innerSL_apply_norm,hV,
    gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply Subtype.ext
  exact (Real.coe_toNNReal d hd).trans (Real.sq_sqrt hd).symm

theorem integrable_and_integral_sq_gaussianProduct_weighted_sum {J : Type*} [Fintype J] (a : J→ℝ) :
    let γ := Measure.pi (fun _ : J ↦ gaussianReal 0 1)
    Integrable (fun x : J→ℝ ↦ (∑ j,a j*x j)^2) γ ∧
      (∫ x : J→ℝ,(∑ j,a j*x j)^2 ∂γ)=∑ j,(a j)^2 := by
  intro γ
  let S (x : J→ℝ) := ∑ j,a j*x j
  let d := ∑ j,(a j)^2
  let r := Real.sqrt d
  let μ := gaussianReal 0 1
  let w (x : ℝ) := r*x
  let f (x : ℝ) := x^2
  have hS : Measurable S := by unfold S; fun_prop
  have hw : Measurable w := by unfold w; fun_prop
  have hf : Continuous f := continuous_id.pow 2
  have hMap : γ.map S=μ.map w := map_gaussianProduct_weighted_sum a
  have hSq : r^2=d := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hW : f ∘ w=fun x ↦ d*f x := by
    funext x
    change (r*x)^2=d*x^2
    rw [mul_pow,hSq]
  have hI : Integrable f μ := (memLp_sq_gaussianReal_zero 1).integrable (by norm_num)
  change Integrable (f ∘ S) γ ∧ (∫ x,f (S x) ∂γ)=d
  constructor
  · rw [← integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable,hMap,
      integrable_map_measure hf.aestronglyMeasurable hw.aemeasurable,hW]
    exact hI.const_mul d
  · rw [← integral_map hS.aemeasurable hf.aestronglyMeasurable,hMap,
      integral_map hw.aemeasurable hf.aestronglyMeasurable]
    change (∫ x,(f ∘ w) x ∂μ)=d
    rw [hW,integral_const_mul,show (∫ x,f x ∂μ)=1 by
      simpa only [NNReal.coe_one] using integral_sq_gaussianReal_zero 1,mul_one]

theorem map_gaussianPi_weightedRows {J I : Type*} [Fintype J] [Fintype I] (a : J→ℝ) :
    let γ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    (Measure.pi (fun _ : J ↦ γ)).map (fun x : J→I→ℝ ↦ ∑ j,a j • x j) =
      γ.map (fun x : I→ℝ ↦ Real.sqrt (∑ j,(a j)^2) • x) := by
  intro γ
  let μ := gaussianReal 0 1
  let e := MeasurableEquiv.curry J I ℝ
  let f := MeasurableEquiv.curry I J ℝ
  let p := MeasurableEquiv.piCongrLeft (fun _ : I×J ↦ ℝ) (Equiv.prodComm J I)
  let P := Measure.pi (fun _ : J ↦ γ)
  let Q := Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ μ))
  have he := (measurePreserving_curry_const (I:=J) (J:=I) μ).symm e
  have hf := measurePreserving_curry_const (I:=I) (J:=J) μ
  have hp := measurePreserving_piCongrLeft (fun _ : I×J ↦ μ) (Equiv.prodComm J I)
  have hSwap : MeasurePreserving (fun x : J→I→ℝ ↦ fun i j ↦ x j i) P Q :=
    hf.comp (hp.comp he)
  let S (x : J→ℝ) := ∑ j,a j*x j
  let T (x : I→J→ℝ) : I→ℝ := fun i ↦ S (x i)
  let r := Real.sqrt (∑ j,(a j)^2)
  have hS : Measurable S := by unfold S; fun_prop
  have hT : Measurable T := measurable_pi_iff.mpr fun i ↦ hS.comp (measurable_pi_apply i)
  have hEq : (fun x : J→I→ℝ ↦ ∑ j,a j • x j)=T ∘ (fun x i j ↦ x j i) := by
    funext x i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,T,S]
  rw [hEq,← Measure.map_map hT hSwap.measurable,hSwap.map_eq]
  change (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : J ↦ μ))).map (fun x i ↦ S (x i)) =
    (Measure.pi (fun _ : I ↦ μ)).map (fun x i ↦ r*x i)
  rw [Measure.pi_map_pi (f:=fun _ : I ↦ S) (fun _ ↦ hS.aemeasurable),
    Measure.pi_map_pi (f:=fun _ : I ↦ fun y : ℝ ↦ r*y) (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
  exact congrArg Measure.pi (funext fun _ ↦ map_gaussianProduct_weighted_sum a)

end NHBandPoisson
