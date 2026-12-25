module

public import NHBandPoisson.CrossoverBulkWishartEntryMoments
public import NHBandPoisson.GaussianRowGramConcentration

/-! The exact Wishart entry variance is the one-column Gaussian
Gram variance divided by the width. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate NNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "ν" => Measure.pi (fun _ : F ↦ circularGaussian (1/2))

def wishartGramCoordinate (imaginary : Bool) (s t : F) (z : F→ℂ) : ℝ :=
  if imaginary then (circularGramProduct t s z).im else (circularGramProduct t s z).re

def crossoverWishartEntryVariance (imaginary : Bool) (s t : F) : ℝ :=
  variance (wishartGramCoordinate imaginary s t) ν

private theorem wishartGramCoordinate_measurable (imaginary : Bool) (s t : F) :
    Measurable (wishartGramCoordinate imaginary s t) := by
  cases imaginary
  · exact Complex.continuous_re.measurable.comp (continuous_circularGramProduct t s).measurable
  · exact Complex.continuous_im.measurable.comp (continuous_circularGramProduct t s).measurable

private theorem wishartGramCoordinate_memLp (imaginary : Bool) (s t : F) :
    MemLp (wishartGramCoordinate imaginary s t) 2 ν := by
  cases imaginary
  · exact Complex.reCLM.comp_memLp' (memLp_circularGramProduct_two t s)
  · exact Complex.imCLM.comp_memLp' (memLp_circularGramProduct_two t s)

private theorem integral_wishartGramCoordinate (imaginary : Bool) (s t : F) :
    (∫ z,wishartGramCoordinate imaginary s t z ∂ν)=
      (if imaginary then (1:M) s t |>.im else (1:M) s t |>.re) := by
  have hI := (memLp_circularGramProduct_two t s).integrable (by norm_num)
  have hMean := integral_circularGramProduct t s
  have hSymm : (1:M) t s=(1:M) s t := by
    by_cases h : s=t
    · subst t
      rfl
    · simp [h,Ne.symm h]
  cases imaginary
  · change (∫ z,(circularGramProduct t s z).re ∂ν)=_
    rw [show (∫ z,(circularGramProduct t s z).re ∂ν)=(∫ z,circularGramProduct t s z ∂ν).re from
      integral_re hI,hMean,hSymm]
    rfl
  · change (∫ z,(circularGramProduct t s z).im ∂ν)=_
    rw [show (∫ z,(circularGramProduct t s z).im ∂ν)=(∫ z,circularGramProduct t s z ∂ν).im from
      integral_im hI,hMean,hSymm]
    rfl

private theorem integral_sq_iidRealAverage_sub_mean
    {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω) [IsProbabilityMeasure η]
    {f : Ω→ℝ} (hf : Measurable f) (hLp : MemLp f 2 η) {W : ℕ} (hW : 0<W) :
    let μ := Measure.pi (fun _ : Fin W ↦ η)
    (∫ x,(iidRealAverage f x-∫ u,f u ∂η)^2 ∂μ)=(W:ℝ)⁻¹*variance f η := by
  intro μ
  let X (j : Fin W) (x : Fin W→Ω) := f (x j)
  have hEval (i : Fin W) : MeasurePreserving (fun x : Fin W→Ω ↦ x i) μ η :=
    measurePreserving_eval _ i
  have hX (i : Fin W) : MemLp (X i) 2 μ := hLp.comp_measurePreserving (hEval i)
  have hSum := memLp_finsetSum (μ:=μ) (Finset.univ : Finset (Fin W)) fun i _ ↦ hX i
  have hEq : iidRealAverage f=fun x : Fin W→Ω ↦ (W:ℝ)⁻¹*(∑ j,X j) x := by
    funext x
    simp only [iidRealAverage,X,Finset.sum_apply]
  have hA : MemLp (iidRealAverage f) 2 μ := by
    rw [hEq]
    simpa only [Finset.sum_apply] using hSum.const_mul (W:ℝ)⁻¹
  have hW₀ : (W:ℝ)≠0 := Nat.cast_ne_zero.mpr hW.ne'
  have hE (j : Fin W) : (∫ x,X j x ∂μ)=∫ x,f x ∂η := by
    have h := integral_map (μ:=μ) (hEval j).measurable.aemeasurable hf.aestronglyMeasurable
    rw [(hEval j).map_eq] at h
    exact h.symm
  have hMean : (∫ x,iidRealAverage f x ∂μ)=∫ x,f x ∂η := by
    change (∫ x,(W:ℝ)⁻¹*∑ j,X j x ∂μ)=_
    rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ (hX i).integrable (by norm_num))]
    simp only [hE,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,inv_mul_cancel₀ hW₀,one_mul]
  have hVar : variance (∑ j,X j) μ=(W:ℝ)*variance f η := by
    change variance (∑ j : Fin W,fun x : Fin W→Ω ↦ f (x j)) (Measure.pi (fun _ : Fin W ↦ η))=_
    rw [variance_sum_pi (X:=fun _ ↦ f) (fun _ ↦ hLp)]
    simp [nsmul_eq_mul]
  rw [← hMean,← variance_eq_integral hA.aemeasurable,hEq,variance_const_mul,hVar]
  field_simp

set_option maxHeartbeats 6000000 in
theorem integral_sq_crossoverWishartCenteredEntry
    {W : ℕ} (hW : 0<W) (imaginary : Bool) (s t : F) :
    (∫ R,crossoverWishartCenteredEntry imaginary s t R^2 ∂ginibreScaledWishartLaw W W k)=
      (W:ℝ)⁻¹*crossoverWishartEntryVariance imaginary s t := by
  let G := Matrix F (Fin W) ℂ
  let σ := circularGaussianRowArrayLaw F (Fin W) (1/2)
  let T (x : G) := ((W:ℝ)⁻¹:ℝ) • complexWishartColumnGram x
  let E := crossoverWishartCenteredEntry imaginary s t
  let f := wishartGramCoordinate imaginary s t
  have hT : Measurable T :=
    (continuous_complexWishartColumnGram.const_smul (W:ℝ)⁻¹).measurable
  have hMap : σ.map T=ginibreScaledWishartLaw W W k := by
    let K (R : M) := ((W:ℝ)⁻¹:ℝ) • R
    have hK : Measurable K := (continuous_id.const_smul (W:ℝ)⁻¹).measurable
    change σ.map T=(σ.map complexWishartColumnGram).map K
    rw [Measure.map_map hK continuous_complexWishartColumnGram.measurable]
    rfl
  have hμ : MeasurePreserving (Matrix.transpose : G→Matrix (Fin W) F ℂ) σ
      (Measure.pi fun _ : Fin W ↦ ν) :=
    measurePreserving_transpose_circularGaussianRowArray (I:=F) (J:=Fin W) (1/2)
  have hEntry (x : G) : T x s t=iidComplexAverage (circularGramProduct t s) xᵀ := by
    simp only [T,complexWishartColumnGram,Matrix.smul_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.transpose_apply,Complex.star_def,circularGramProduct,iidComplexAverage,Complex.real_smul,mul_comm]
  have hE (x : G) : E (T x)=iidRealAverage f xᵀ-(∫ z,f z ∂ν) := by
    rw [show (∫ z,f z ∂ν)=(if imaginary then (1:M) s t |>.im else (1:M) s t |>.re)
      from integral_wishartGramCoordinate imaginary s t]
    cases imaginary
    · simp only [E,crossoverWishartCenteredEntry,Bool.false_eq_true,ite_false,Matrix.sub_apply,Complex.sub_re,
        hEntry]
      exact congrArg (fun y : ℝ ↦ y-((1:M) s t).re) (iidComplexAverage_re (circularGramProduct t s) xᵀ)
    · simp only [E,crossoverWishartCenteredEntry,ite_true,Matrix.sub_apply,Complex.sub_im,hEntry]
      exact congrArg (fun y : ℝ ↦ y-((1:M) s t).im) (iidComplexAverage_im (circularGramProduct t s) xᵀ)
  have h₁ := integral_map (μ:=σ) hT.aemeasurable
    (((measurable_crossoverWishartCenteredEntry imaginary s t).pow_const 2).aestronglyMeasurable)
  rw [hMap] at h₁
  change (∫ R,E R^2 ∂ginibreScaledWishartLaw W W k)=_
  rw [h₁]
  change (∫ x,E (T x)^2 ∂σ)=_
  simp_rw [hE]
  have hf := wishartGramCoordinate_measurable imaginary s t
  have hTest : Measurable (fun x : Fin W→F→ℂ ↦ (iidRealAverage f x-∫ z,f z ∂ν)^2) := by
    apply Measurable.pow_const
    exact ((Finset.measurable_fun_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)).const_mul _).sub_const _
  have h₂ := integral_map (μ:=σ) hμ.measurable.aemeasurable hTest.aestronglyMeasurable
  rw [hμ.map_eq] at h₂
  rw [← h₂]
  exact integral_sq_iidRealAverage_sub_mean ν hf (wishartGramCoordinate_memLp imaginary s t) hW

end NHBandPoisson
