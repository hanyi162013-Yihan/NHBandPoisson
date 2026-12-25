module

public import NHBandPoisson.GinibreWishartQuadraticLaw
public import NHBandPoisson.GammaCenteredFourthMoment
public import NHBandPoisson.AlignedJacobian

/-! Exact centered moments of width-normalized Wishart quadratic forms. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

set_option maxHeartbeats 4500000 in
theorem integrable_and_integral_ginibreWishartUnitQuadratic_centered_moments
    (r : ℕ) (v : F→ℂ) (hv : directionLengthSq v=1) :
    let W := ((r+1:ℕ):ℝ)
    let μ := ginibreScaledWishartLaw W (r+1) k
    let X (R : M) := ginibreWishartQuadraticValue v R-1
    Integrable X μ ∧ (∫ R,X R ∂μ)=0 ∧
      Integrable (fun R ↦ X R^2) μ ∧ (∫ R,X R^2 ∂μ)=W⁻¹ ∧
      Integrable (fun R ↦ X R^4) μ ∧ (∫ R,X R^4 ∂μ)=3/W^2+6/W^3 := by
  intro W μ X
  have hW : 0<W := by unfold W; positivity
  let f (R : M) := W*ginibreWishartQuadraticValue v R
  let γ := gammaMeasure (r+1) 1
  have hf : Measurable f := ((continuous_ginibreWishartQuadraticValue v).const_mul W).measurable
  have hMap : μ.map f=γ := map_ginibreScaledWishartLaw_quadratic r W hW v hv
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have hI₁ : Integrable (fun x : ℝ ↦ x) γ := by simpa only [pow_one] using integrable_gammaNatShape_pow r 1
  have hI₂ : Integrable (fun x : ℝ ↦ x^2) γ := integrable_gammaNatShape_pow r 2
  have h₁ : (∫ x : ℝ,x ∂γ)=W := by
    simpa only [γ,W,Nat.cast_add,Nat.cast_one] using integral_gammaNatShape_id r
  have h₂ : (∫ x : ℝ,(x-W)^2 ∂γ)=W := by
    have hA : Integrable (fun x : ℝ ↦ x^2-2*W*x) γ := hI₂.sub (hI₁.const_mul (2*W))
    have hSub : (∫ x : ℝ,x^2-2*W*x ∂γ)=(∫ x : ℝ,x^2 ∂γ)-(∫ x : ℝ,2*W*x ∂γ) :=
      integral_sub hI₂ (hI₁.const_mul (2*W))
    simp_rw [show ∀ x : ℝ,(x-W)^2=x^2-2*W*x+W^2 by intro x; ring]
    rw [integral_add hA (integrable_const _),hSub,
      integral_const_mul,integral_const,probReal_univ,one_smul,h₁]
    rw [show (∫ x : ℝ,x^2 ∂γ)=W*(W+1) from integral_gammaNatShape_sq r]
    ring
  have hPow (p : ℕ) (hI : Integrable (fun x : ℝ ↦ (x-W)^p) γ) :
      Integrable (fun R ↦ X R^p) μ ∧
      (∫ R,X R^p ∂μ)=(∫ x : ℝ,(x-W)^p ∂γ)/W^p := by
    let g (x : ℝ) := (x-W)^p/W^p
    have hg : Measurable g := ((continuous_id.sub continuous_const).pow p |>.div_const _).measurable
    have hG : Integrable g (μ.map f) := hMap ▸ hI.div_const _
    have hEq (R : M) : g (f R)=X R^p := by
      have he : f R-W=W*X R := by dsimp [f,X]; ring
      dsimp only [g]
      rw [he,mul_pow,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hW.ne')]
    refine ⟨?_,?_⟩
    · simpa only [Function.comp_def,hEq] using
        (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).mp hG
    · have h := integral_map (μ:=μ) hf.aemeasurable hg.aestronglyMeasurable
      rw [hMap] at h
      simp_rw [hEq] at h
      rw [← h]
      unfold g
      rw [integral_div]
  obtain ⟨hJ₁,e₁⟩ := hPow 1 (by
    simp only [pow_one]
    exact hI₁.sub (integrable_const W))
  obtain ⟨hJ₂,e₂⟩ := hPow 2 (by
    simp_rw [show ∀ x : ℝ,(x-W)^2=x^2-2*W*x+W^2 by intro x; ring]
    exact (hI₂.sub (hI₁.const_mul (2*W))).add (integrable_const _))
  obtain ⟨hJ₄,e₄⟩ := hPow 4 (integrable_gammaNatShape_centered_four r)
  refine ⟨by simpa only [pow_one] using hJ₁,?_,hJ₂,?_,hJ₄,?_⟩
  · simp only [pow_one] at e₁
    have hSub : (∫ x : ℝ,x-W ∂γ)=(∫ x : ℝ,x ∂γ)-(∫ _ : ℝ,W ∂γ) :=
      integral_sub hI₁ (integrable_const W)
    rw [e₁,hSub,h₁,integral_const,probReal_univ,
      one_smul,sub_self,zero_div]
  · rw [e₂,h₂]
    field_simp
  · rw [e₄,show (∫ x : ℝ,(x-W)^4 ∂γ)=3*W^2+6*W from integral_gammaNatShape_centered_four r]
    field_simp

private theorem ginibreWishartQuadraticValue_smul_direction (c : ℝ) (v : F→ℂ) (R : M) :
    ginibreWishartQuadraticValue ((c:ℂ) • v) R=c^2*ginibreWishartQuadraticValue v R := by
  have hStar : star ((c:ℂ) • v)=(c:ℂ) • star v := by
    ext i
    simp [smul_eq_mul]
  unfold ginibreWishartQuadraticValue
  rw [hStar,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_smul,smul_eq_mul,
    ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,pow_two]

set_option maxHeartbeats 5000000 in
theorem integrable_and_integral_ginibreWishartQuadratic_centered_moments
    (r : ℕ) (v : F→ℂ) :
    let W := ((r+1:ℕ):ℝ)
    let μ := ginibreScaledWishartLaw W (r+1) k
    let D := directionLengthSq v
    let X (R : M) := ginibreWishartQuadraticValue v R-D
    Integrable X μ ∧ (∫ R,X R ∂μ)=0 ∧
      Integrable (fun R ↦ X R^2) μ ∧ (∫ R,X R^2 ∂μ)=D^2/W ∧
      Integrable (fun R ↦ X R^4) μ ∧ (∫ R,X R^4 ∂μ)=D^4*(3/W^2+6/W^3) := by
  intro W μ D X
  rcases (directionLengthSq_nonneg v).eq_or_lt with h₀|hD
  · have hv : v=0 := (directionLengthSq_eq_zero_iff v).mp h₀.symm
    subst v
    simp [D,X,directionLengthSq,ginibreWishartQuadraticValue]
  let s := Real.sqrt D
  have hs : 0<s := Real.sqrt_pos.mpr hD
  have hs₂ : s^2=D := Real.sq_sqrt hD.le
  let y := ((s⁻¹:ℝ):ℂ) • v
  have hy : directionLengthSq y=1 := by
    dsimp only [y]
    rw [directionLengthSq_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      inv_pow,hs₂,inv_mul_cancel₀ hD.ne']
  have hv : v=(s:ℂ) • y := by
    dsimp only [y]
    rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hs.ne',Complex.ofReal_one,one_smul]
  obtain ⟨hI₁,h₁,hI₂,h₂,hI₄,h₄⟩ := integrable_and_integral_ginibreWishartUnitQuadratic_centered_moments r y hy
  let Y (R : M) := ginibreWishartQuadraticValue y R-1
  have hEq (R : M) : X R=D*Y R := by
    have h := ginibreWishartQuadraticValue_smul_direction s y R
    rw [← hv,hs₂] at h
    change ginibreWishartQuadraticValue v R-D=D*(ginibreWishartQuadraticValue y R-1)
    rw [h,mul_sub,mul_one]
  change Integrable Y μ at hI₁
  change (∫ R,Y R ∂μ)=0 at h₁
  change Integrable (fun R ↦ Y R^2) μ at hI₂
  change (∫ R,Y R^2 ∂μ)=W⁻¹ at h₂
  change Integrable (fun R ↦ Y R^4) μ at hI₄
  change (∫ R,Y R^4 ∂μ)=3/W^2+6/W^3 at h₄
  rw [show X=fun R ↦ D*Y R from funext hEq]
  simp only [mul_pow]
  refine ⟨hI₁.const_mul D,?_,hI₂.const_mul _,?_,hI₄.const_mul _,?_⟩
  · rw [integral_const_mul,h₁,mul_zero]
  · rw [integral_const_mul,h₂,div_eq_mul_inv]
  · rw [integral_const_mul,h₄]

end NHBandPoisson
