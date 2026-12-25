module

public import NHBandPoisson.CrossoverBulkWishartMoments
public import NHBandPoisson.GinibreWishartMatrixConcentration
public import NHBandPoisson.GinibreWishartQuadraticMoments

/-! The centered Wishart entry coordinates are mean zero and have
uniform second and fourth moments at the radial fluctuation scale. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

def crossoverWishartCenteredEntry (imaginary : Bool) (i j : F) (R : M) : ℝ :=
  if imaginary then ((R-1) i j).im else ((R-1) i j).re

theorem measurable_crossoverWishartCenteredEntry (imaginary : Bool) (i j : F) :
    Measurable (crossoverWishartCenteredEntry imaginary i j) := by
  have h₀ : Measurable (fun R : M ↦ R i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have h : Measurable (fun R : M ↦ (R-1) i j) := h₀.sub_const ((1:M) i j)
  cases imaginary
  · exact Complex.continuous_re.measurable.comp h
  · exact Complex.continuous_im.measurable.comp h

private theorem pow_sub_average_le (x y z : ℝ) (p : ℕ) (hp : Even p) :
    (x-(y+z)/2)^p≤2^(p-1)*(x^p+2^(p-1)*(y^p+z^p)) := by
  have h : |x-(y+z)/2|≤|x|+(|y|+|z|) := by
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    refine (div_le_self (abs_nonneg _) (by norm_num)).trans (abs_add_le _ _)
  calc
    _ = |x-(y+z)/2|^p := (hp.pow_abs _).symm
    _ ≤ (|x|+(|y|+|z|))^p := pow_le_pow_left₀ (abs_nonneg _) h _
    _ ≤ 2^(p-1)*(|x|^p+(|y|+|z|)^p) := add_pow_le (abs_nonneg _) (by positivity) _
    _ ≤ 2^(p-1)*(|x|^p+2^(p-1)*(|y|^p+|z|^p)) := by
      gcongr
      exact add_pow_le (abs_nonneg _) (abs_nonneg _) p
    _ = _ := by simp only [hp.pow_abs]

set_option maxHeartbeats 5500000 in
theorem integrable_and_integral_crossoverWishartCenteredEntry_moments
    (r : ℕ) (imaginary : Bool) (i j : F) :
    let W := ((r+1:ℕ):ℝ)
    let μ := ginibreScaledWishartLaw W (r+1) k
    let X := crossoverWishartCenteredEntry imaginary i j
    Integrable X μ ∧ (∫ R,X R ∂μ)=0 ∧
      Integrable (fun R ↦ X R^2) μ ∧ (∫ R,X R^2 ∂μ)≤10/W ∧
      Integrable (fun R ↦ X R^4) μ ∧ (∫ R,X R^4 ∂μ)≤1224/W^2 := by
  intro W μ X
  let : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreScaledWishartLaw_self k (r+1)
  let P (v : F→ℂ) (R : M) := ginibreWishartQuadraticValue v R-1
  have hW : 0<W := by unfold W; positivity
  have hW₁ : 1≤W := by unfold W; exact_mod_cast (Nat.succ_le_succ (Nat.zero_le r))
  have hFour : 3/W^2+6/W^3≤9/W^2 := by
    have h : W^2≤W^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hW₁ (sq_nonneg W)]
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤6) (by positivity : 0<W^2) h
    linarith only [h₂,show 3/W^2+6/W^2=9/W^2 by ring]
  have hPow (v : F→ℂ) (hv : directionLengthSq v=1) (p : ℕ) (hp : p=2 ∨ p=4) :
      Integrable (fun R ↦ P v R^p) μ ∧
        (∫ R,P v R^p ∂μ)≤(if p=2 then W⁻¹ else 9/W^2) := by
    obtain ⟨_,_,hI₂,h₂,hI₄,h₄⟩ := integrable_and_integral_ginibreWishartUnitQuadratic_centered_moments r v hv
    rcases hp with rfl|rfl
    · exact ⟨hI₂,h₂.le⟩
    · exact ⟨hI₄,h₄.trans_le hFour⟩
  let A := P (Pi.single i 1)
  let B := P (Pi.single j 1)
  let C := P (ginibreWishartPairDirection imaginary i j)
  have hA := integrable_and_integral_ginibreWishartUnitQuadratic_centered_moments r
    (Pi.single i 1) (directionLengthSq_wishartSingle i)
  have hB := integrable_and_integral_ginibreWishartUnitQuadratic_centered_moments r
    (Pi.single j 1) (directionLengthSq_wishartSingle j)
  have hC := integrable_and_integral_ginibreWishartUnitQuadratic_centered_moments r
    (ginibreWishartPairDirection imaginary i j) (directionLengthSq_wishartPair imaginary i j)
  by_cases hij : i=j
  · subst j
    cases imaginary
    · have he (R : M) : X R=A R := by
        simp [X,A,P,crossoverWishartCenteredEntry,ginibreWishartQuadraticValue_single,Complex.sub_re]
      rw [funext he]
      refine ⟨hA.1,hA.2.1,hA.2.2.1,?_,hA.2.2.2.2.1,?_⟩
      · rw [hA.2.2.2.1,← one_div]
        exact div_le_div_of_nonneg_right (by norm_num) hW.le
      · exact (hA.2.2.2.2.2.trans_le hFour).trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
    · have hZero : X =ᵐ[μ] (fun _ ↦ 0) := by
        filter_upwards [ae_ginibreScaledWishartLaw_isHermitian W (r+1) k] with R hR
        have hi := congrArg Complex.im (hR.apply i i)
        simp only [Complex.star_def,Complex.conj_im] at hi
        simpa only [X,crossoverWishartCenteredEntry,ite_true,Matrix.sub_apply,Matrix.one_apply_eq,
          Complex.sub_im,Complex.one_im,sub_zero] using (show (R i i).im=0 by linarith only [hi])
      refine ⟨(integrable_const (μ:=μ) (0:ℝ)).congr hZero.symm,?_,?_,?_,?_,?_⟩
      · rw [integral_congr_ae hZero,integral_zero]
      · exact (integrable_const (μ:=μ) (0:ℝ)).congr (hZero.mono fun R hR ↦ by simp [hR])
      · rw [integral_congr_ae (hZero.mono fun R hR ↦ by simp [hR] : (fun R ↦ X R^2) =ᵐ[μ] (fun _ ↦ 0)),
          integral_zero]
        positivity
      · exact (integrable_const (μ:=μ) (0:ℝ)).congr (hZero.mono fun R hR ↦ by simp [hR])
      · rw [integral_congr_ae (hZero.mono fun R hR ↦ by simp [hR] : (fun R ↦ X R^4) =ᵐ[μ] (fun _ ↦ 0)),
          integral_zero]
        positivity
  let D (R : M) := C R-(A R+B R)/2
  let e : ℝ := if imaginary then -1 else 1
  have he : X =ᵐ[μ] (fun R ↦ e*D R) := by
    filter_upwards [ae_ginibreScaledWishartLaw_isHermitian W (r+1) k] with R hR
    cases imaginary
    · simp only [X,crossoverWishartCenteredEntry,Bool.false_eq_true,ite_false,e,one_mul,Matrix.sub_apply,Matrix.one_apply_ne hij,
        sub_zero,D,A,B,C,P,ginibreWishartQuadraticValue_single,ginibreWishartQuadraticValue_realPair R hR hij]
      ring
    · simp only [X,crossoverWishartCenteredEntry,ite_true,e,neg_one_mul,Matrix.sub_apply,Matrix.one_apply_ne hij,
        sub_zero,D,A,B,C,P,ginibreWishartQuadraticValue_single,ginibreWishartQuadraticValue_imaginaryPair R hR hij]
      ring
  have hDA : Integrable A μ := hA.1
  have hDB : Integrable B μ := hB.1
  have hDC : Integrable C μ := hC.1
  have hD : Integrable D μ := hDC.sub ((hDA.add hDB).div_const _)
  have hDm : (∫ R,D R ∂μ)=0 := by
    unfold D
    rw [show (∫ R,C R-(A R+B R)/2 ∂μ)=(∫ R,C R ∂μ)-(∫ R,(A R+B R)/2 ∂μ)
      from integral_sub hDC ((hDA.add hDB).div_const _),integral_div,integral_add hDA hDB]
    rw [show (∫ R,A R ∂μ)=0 from hA.2.1,show (∫ R,B R ∂μ)=0 from hB.2.1,
      show (∫ R,C R ∂μ)=0 from hC.2.1,add_zero,zero_div,sub_zero]
  have hBound (p : ℕ) (hp : p=2 ∨ p=4) :
      Integrable (fun R ↦ X R^p) μ ∧ (∫ R,X R^p ∂μ)≤
        2^(p-1)*((if p=2 then W⁻¹ else 9/W^2)+2^(p-1)*(2*(if p=2 then W⁻¹ else 9/W^2))) := by
    have hpE : Even p := by rcases hp with rfl|rfl <;> decide
    have hep : e^p=1 := by cases imaginary <;> rcases hp with rfl|rfl <;> norm_num [e]
    obtain ⟨hI₁,h₁⟩ := hPow _ (directionLengthSq_wishartSingle i) p hp
    obtain ⟨hI₂,h₂⟩ := hPow _ (directionLengthSq_wishartSingle j) p hp
    obtain ⟨hI₃,h₃⟩ := hPow _ (directionLengthSq_wishartPair imaginary i j) p hp
    change Integrable (fun R ↦ A R^p) μ at hI₁
    change Integrable (fun R ↦ B R^p) μ at hI₂
    change Integrable (fun R ↦ C R^p) μ at hI₃
    have hV₁ : Integrable (fun R ↦ (2:ℝ)^(p-1)*(A R^p+B R^p)) μ :=
      (hI₁.add hI₂).const_mul _
    let V (R : M) := 2^(p-1)*(C R^p+2^(p-1)*(A R^p+B R^p))
    have hV : Integrable V μ := (hI₃.add ((hI₁.add hI₂).const_mul _)).const_mul _
    have hU : ∀ᵐ R ∂μ, ‖X R^p‖≤V R := by
      filter_upwards [he] with R hR
      rw [hR,mul_pow,hep,one_mul,Real.norm_of_nonneg (hpE.pow_nonneg _)]
      exact pow_sub_average_le (C R) (A R) (B R) p hpE
    have hI := hV.mono' ((measurable_crossoverWishartCenteredEntry imaginary i j).pow_const p).aestronglyMeasurable hU
    refine ⟨hI,(integral_mono_ae hI hV (hU.mono fun R hR ↦ (le_abs_self _).trans hR)).trans ?_⟩
    change (∫ R,2^(p-1)*(C R^p+2^(p-1)*(A R^p+B R^p)) ∂μ)≤_
    rw [integral_const_mul,integral_add hI₃ hV₁,integral_const_mul,integral_add hI₁ hI₂]
    rw [two_mul]
    gcongr
  have hX₀ : (∫ R,X R ∂μ)=0 := by
    rw [integral_congr_ae he,integral_const_mul,hDm,mul_zero]
  obtain ⟨hI₂,h₂⟩ := hBound 2 (Or.inl rfl)
  obtain ⟨hI₄,h₄⟩ := hBound 4 (Or.inr rfl)
  refine ⟨(hD.const_mul _).congr he.symm,hX₀,hI₂,?_,hI₄,?_⟩
  · refine h₂.trans_eq ?_
    norm_num
    ring
  · refine h₄.trans_eq ?_
    norm_num
    ring

end NHBandPoisson
