module

public import NHBandPoisson.ComplexKernelGaussian

/-! Complete the square in the Gaussian integral on a constrained
complex fibre. The displaced mean is the projected shift. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal Matrix ComplexConjugate

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem directionLengthSq_mulVec_add_of_orthogonal (B : Matrix I J ℂ) (y : J → ℂ)
    (s : I → ℂ) (h : Bᴴ*ᵥs=0) :
    directionLengthSq (B*ᵥy+s)=directionLengthSq (B*ᵥy)+directionLengthSq s := by
  let r := B*ᵥy
  have hOrth : (fun i ↦ conj (r i))⬝ᵥs=0 := by
    have he : (fun i ↦ conj (r i))=(fun j ↦ conj (y j))ᵥ*Bᴴ := by
      funext i
      simp only [r,Matrix.mulVec,Matrix.vecMul,dotProduct,map_sum,map_mul,Matrix.conjTranspose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [he,← Matrix.dotProduct_mulVec,h,dotProduct_zero]
  have hRe : (∑ i, (r i*conj (s i)).re)=0 := by
    have he := congrArg (fun u : ℂ ↦ (conj u).re) hOrth
    simp only [dotProduct,map_sum,map_mul,Complex.conj_conj,map_zero,Complex.zero_re] at he
    exact (map_sum Complex.reCLM _ _).symm.trans he
  change directionLengthSq (r+s)=_
  unfold directionLengthSq
  simp only [Pi.add_apply,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
    Finset.sum_add_distrib,← Finset.mul_sum,hRe,mul_zero,add_zero,r]

set_option maxHeartbeats 1600000 in
theorem lintegral_complexKernelGaussian_shift {σ : ℝ≥0} (hσ : 0<σ)
    (B : Matrix I J ℂ) (hB : (Bᴴ*B).det≠0) (s : I → ℂ)
    {F : (I → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    let P := kernelCoordinateProjection B
    ENNReal.ofReal (Bᴴ*B).det.re *
      (∫⁻ x : J → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq (B*ᵥx+s)/(2*(σ:ℝ))))*F (B*ᵥx))=
      ENNReal.ofReal (Real.exp (-directionLengthSq (s-P*ᵥs)/(2*(σ:ℝ))))*
        (ENNReal.ofReal ((2*Real.pi*(σ:ℝ))^Fintype.card J)*
          ∫⁻ x, F (P*ᵥ(x-s)) ∂Measure.pi (fun _ : I ↦ circularGaussian σ)) := by
  intro P
  let a := (Bᴴ*B)⁻¹*ᵥ(Bᴴ*ᵥs)
  let S := B*ᵥa
  let E := s-S
  let U : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-directionLengthSq E/(2*(σ:ℝ))))
  let c : ℝ≥0∞ := ENNReal.ofReal (Bᴴ*B).det.re
  let g (v : I → ℂ) := F (v-S)
  let f (x : J → ℂ) := ENNReal.ofReal (Real.exp (-directionLengthSq (B*ᵥx)/(2*(σ:ℝ))))*g (B*ᵥx)
  have hS : S=P*ᵥs := by
    unfold S a P kernelCoordinateProjection
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have hE : Bᴴ*ᵥE=0 := by
    unfold E S a
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
      Matrix.one_mulVec,sub_self]
  have hBadd (x : J → ℂ) : B*ᵥx+s=B*ᵥ(x+a)+E := by
    rw [Matrix.mulVec_add]
    unfold E S
    abel
  have hRec (x : J → ℂ) : (B*ᵥ(x+a))-S=B*ᵥx := by
    rw [Matrix.mulVec_add]
    exact add_sub_cancel_right _ _
  have hInt (x : J → ℂ) :
      ENNReal.ofReal (Real.exp (-directionLengthSq (B*ᵥx+s)/(2*(σ:ℝ))))*F (B*ᵥx)=U*f (x+a) := by
    rw [hBadd,directionLengthSq_mulVec_add_of_orthogonal B _ E hE]
    unfold U f g
    rw [hRec,neg_add,add_div,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  have hg : Measurable g := hF.comp (measurable_id.sub_const _)
  have hf : Measurable f := by
    unfold f
    have hm : Measurable (fun x : J → ℂ ↦ B*ᵥx) := (continuous_const.matrix_mulVec continuous_id).measurable
    exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((continuous_directionLengthSq.measurable.comp hm).neg.div_const _))).mul (hg.comp hm)
  have hFibre := lintegral_complexKernelGaussian hσ B hB hg
  have hTranslate : (∫⁻ x, f (x+a))=∫⁻ x, f x :=
    (measurePreserving_add_right volume a).lintegral_comp hf
  have hSplit : (∫⁻ x : J → ℂ, ENNReal.ofReal (Real.exp (-directionLengthSq (B*ᵥx+s)/(2*(σ:ℝ))))*F (B*ᵥx))=
      U*(∫⁻ x, f x) := by
    have hfa : Measurable (fun x ↦ f (x+a)) := hf.comp (measurable_id.add_const a)
    rw [lintegral_congr hInt,lintegral_const_mul U hfa,hTranslate]
  rw [hSplit,mul_left_comm c U]
  change U*(c*(∫⁻ x,f x))=_
  rw [show c*(∫⁻ x,f x)=_ from hFibre]
  simp only [U,E,hS,g,Matrix.mulVec_sub,P]

end NHBandPoisson
