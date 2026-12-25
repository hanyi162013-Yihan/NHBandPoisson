module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The energy decrease under one-coordinate contraction in Appendix E.2. -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def phaseQuadraticEnergy (A : Matrix I I ℂ) (g : I → ℂ) : ℝ :=
  (star g ⬝ᵥ A *ᵥ g).re

noncomputable def phaseGibbsInteraction (A : Matrix I I ℂ) (ε : ℝ) (g : I → ℂ) (i : I) : ℝ :=
  2*(conj (g i)*(A*ᵥg) i).re-2*ε*(A i i).re*‖g i‖^2

def phaseScaleCoordinate (i : I) (s : ℝ) (g : I → ℂ) : I → ℂ :=
  Function.update g i ((s:ℂ)*g i)

theorem phaseScaleCoordinate_eq_add (i : I) (s : ℝ) (g : I → ℂ) :
    phaseScaleCoordinate i s g=g+((s-1:ℝ):ℂ) • Pi.single i (g i) := by
  funext j
  by_cases h : j=i
  · subst j
    simp [phaseScaleCoordinate,smul_eq_mul,sub_mul]
  · simp [phaseScaleCoordinate,Function.update_of_ne h,Pi.single_eq_of_ne h]

private theorem star_single_dotProduct (i : I) (z : ℂ) (v : I → ℂ) :
    star (Pi.single i z) ⬝ᵥ v=conj z*v i := by
  unfold dotProduct
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]

private theorem mulVec_single_coordinate (A : Matrix I I ℂ) (i j : I) (z : ℂ) :
    (A*ᵥPi.single i z) j=A j i*z := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]

theorem phaseQuadraticEnergy_scaleCoordinate (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (g : I → ℂ) (i : I) (s : ℝ) :
    phaseQuadraticEnergy A (phaseScaleCoordinate i s g)=phaseQuadraticEnergy A g+
      2*(s-1)*(conj (g i)*(A*ᵥg) i).re+(s-1)^2*(A i i).re*‖g i‖^2 := by
  rw [phaseScaleCoordinate_eq_add]
  let e : I → ℂ := Pi.single i (g i)
  let r : ℝ := s-1
  change phaseQuadraticEnergy A (g+(r:ℂ) • e)=phaseQuadraticEnergy A g+
    2*r*(conj (g i)*(A*ᵥg) i).re+r^2*(A i i).re*‖g i‖^2
  have hs : star ((r:ℂ) • e)=(r:ℂ) • star e := by
    funext j
    change conj ((r:ℂ)*e j)=(r:ℂ)*conj (e j)
    simp only [map_mul,Complex.conj_ofReal]
  have hC := hA.star_dotProduct_mulVec_comm e g
  have hCross : (star g ⬝ᵥ A*ᵥe).re=(conj (g i)*(A*ᵥg) i).re := by
    rw [← hC]
    change (conj (star (Pi.single i (g i)) ⬝ᵥ A*ᵥg)).re=_
    rw [Complex.conj_re,star_single_dotProduct]
  have hSelf : (star e ⬝ᵥ A*ᵥe).re=(A i i).re*‖g i‖^2 := by
    change (star (Pi.single i (g i)) ⬝ᵥ A*ᵥPi.single i (g i)).re=_
    rw [star_single_dotProduct,mulVec_single_coordinate]
    rw [show conj (g i)*(A i i*g i)=((‖g i‖^2:ℝ):ℂ)*A i i by
      rw [show conj (g i)*(A i i*g i)=(g i*conj (g i))*A i i by ring,
        Complex.mul_conj,← Complex.sq_norm]]
    rw [Complex.re_ofReal_mul,mul_comm]
  have hLeft : (star e ⬝ᵥ A*ᵥg).re=(conj (g i)*(A*ᵥg) i).re := by
    change (star (Pi.single i (g i)) ⬝ᵥ A*ᵥg).re=_
    rw [star_single_dotProduct]
  simp only [phaseQuadraticEnergy,star_add,hs,Matrix.mulVec_add,Matrix.mulVec_smul,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,Complex.add_re,
    Complex.re_ofReal_mul,hCross,hSelf,hLeft]
  dsimp [r]
  ring

theorem phaseQuadraticEnergy_contraction_le (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (g : I → ℂ) (i : I) {ε s : ℝ} (hs : 1-2*ε≤s) (hs' : s≤1)
    (hDiag : 0≤(A i i).re) :
    phaseQuadraticEnergy A (phaseScaleCoordinate i s g)≤
      phaseQuadraticEnergy A g-(1-s)*phaseGibbsInteraction A ε g i := by
  rw [phaseQuadraticEnergy_scaleCoordinate A hA]
  unfold phaseGibbsInteraction
  have h₁ : 0≤(1-s)*(2*ε-(1-s)) :=
    mul_nonneg (sub_nonneg.mpr hs') (by linarith)
  have h₂ := mul_nonneg (mul_nonneg h₁ hDiag) (sq_nonneg ‖g i‖)
  nlinarith only [h₂]

noncomputable def phaseRadialRemainder (r : ℝ) : ℝ := -r-Real.log (1-r)

theorem phaseRadialRemainder_mono {u v : ℝ} (hu : 0≤u) (huv : u≤v) (hv : v<1) :
    phaseRadialRemainder u≤phaseRadialRemainder v := by
  have h₁ : 0<1-u := by linarith
  have h₂ : 0<1-v := by linarith
  have hLog := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₂.ne' h₁.ne'] at hLog
  have hR : (1-v)/(1-u)-1≤u-v := by
    rw [sub_le_iff_le_add]
    apply (div_le_iff₀ h₁).mpr
    nlinarith [mul_nonneg hu (sub_nonneg.mpr huv)]
  unfold phaseRadialRemainder
  linarith only [hLog.trans hR]

end NHBandPoisson
