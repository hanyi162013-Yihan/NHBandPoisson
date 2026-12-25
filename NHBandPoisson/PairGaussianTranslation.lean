module

public import NHBandPoisson.SupportedEigenlineTranslation
public import NHBandPoisson.RingFiberTranslation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! A common translation of two eigenvalues has Gaussian cost at most
six times the scalar matrix size. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def gaussianBandFrobeniusSq (A : BandMatrix W ℓ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖^2

noncomputable def gaussianBandPairing (P A : BandMatrix W ℓ) : ℂ :=
  ∑ i, ∑ j, P i j*conj (A i j)

theorem gaussianBandFrobeniusSq_add_smul (A P : BandMatrix W ℓ) (ζ : ℂ) :
    gaussianBandFrobeniusSq (A+ζ • P)=gaussianBandFrobeniusSq A+
      ‖ζ‖^2*gaussianBandFrobeniusSq P+2*(ζ*gaussianBandPairing P A).re := by
  have h (i j : Site W ℓ) :
      ‖(A+ζ • P) i j‖^2=‖A i j‖^2+‖ζ‖^2*‖P i j‖^2+2*(ζ*(P i j*conj (A i j))).re := by
    have hNorm : ‖ζ*P i j‖^2=‖ζ‖^2*‖P i j‖^2 := by rw [norm_mul,mul_pow]
    have hRe : ((A i j)*conj (ζ*P i j)).re=(ζ*(P i j*conj (A i j))).re := by
      rw [← Complex.conj_re ((A i j)*conj (ζ*P i j))]
      simp only [map_mul,Complex.conj_conj]
      apply congrArg Complex.re
      ring
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,← Complex.normSq_eq_norm_sq,
      Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hNorm,hRe]
  unfold gaussianBandFrobeniusSq gaussianBandPairing
  simp_rw [h,Finset.sum_add_distrib,Finset.mul_sum,Complex.re_sum]
  simp only [Finset.mul_sum]

theorem exp_gaussianBand_translate (A P : BandMatrix W ℓ) (ζ : ℂ) :
    Real.exp (-3*(W:ℝ)*gaussianBandFrobeniusSq (A+ζ • P))=
      Real.exp (-3*(W:ℝ)*gaussianBandFrobeniusSq A)*
        (Real.exp (-(3*(W:ℝ)*gaussianBandFrobeniusSq P)*‖ζ‖^2)*
          ‖Complex.exp (-(3*(W:ℂ))*gaussianBandPairing P A*ζ)‖^2) := by
  rw [gaussianBandFrobeniusSq_add_smul,norm_complex_exp_linear_sq,← Real.exp_add,← Real.exp_add]
  apply congrArg Real.exp
  have h (p : ℂ) : (-(3*(W:ℂ))*p*ζ).re=-(3*(W:ℝ))*(ζ*p).re := by
    rw [mul_assoc,mul_comm p ζ,show -(3*(W:ℂ))=((-(3*(W:ℝ)):ℝ):ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [h]
  ring

theorem exists_supportedPairTranslation_gaussianCost
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hR : ∀ b, R b b)
    (v w : BandVector W ℓ) :
    ∃ P : BandMatrix W ℓ, (∀ i j, ¬R i.1 j.1 → P i j=0) ∧ P *ᵥ v=v ∧ P *ᵥ w=w ∧
      3*(W:ℝ)*gaussianBandFrobeniusSq P≤6*((W*ℓ:ℕ):ℝ) := by
  obtain ⟨P,hP,hv,hw,hN⟩ := exists_supportedTranslation_fixes_two R hR v w
  refine ⟨P,hP,hv,hw,?_⟩
  unfold gaussianBandFrobeniusSq
  refine (mul_le_mul_of_nonneg_left hN (by positivity : 0≤3*(W:ℝ))).trans_eq ?_
  push_cast
  ring

end NHBandPoisson
