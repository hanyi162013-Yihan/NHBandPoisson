module

public import NHBandPoisson.JointAffineAdjugateWeight
public import NHBandPoisson.JointConstraintScaling
public import NHBandPoisson.AlignedJacobian
public import NHBandPoisson.KernelSphereLaw

/-! The pin masses in the joint area formula and coarea divisor combine
to the two projective Gaussian densities. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

theorem sqrt_directionLengthSq_smul_normalizedGaussianDirection {I : Type*} [Fintype I]
    (v : I → ℂ) (hv : v≠0) :
    (Real.sqrt (directionLengthSq v):ℂ) • normalizedGaussianDirection v=v := by
  have h : 0<directionLengthSq v := lt_of_le_of_ne (directionLengthSq_nonneg v)
    (fun he ↦ hv ((directionLengthSq_eq_zero_iff v).mp he.symm))
  have hr : (Real.sqrt (directionLengthSq v):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'
  rw [normalizedGaussianDirection,Complex.ofReal_inv,smul_smul,mul_inv_cancel₀ hr,one_smul]

theorem norm_normalizedGaussianDirection_pin_sq {I : Type*} [Fintype I]
    (v : I → ℂ) (i : I) (hi : v i=1) :
    ‖normalizedGaussianDirection v i‖^2=(directionLengthSq v)⁻¹ := by
  unfold normalizedGaussianDirection
  rw [Pi.smul_apply,smul_eq_mul,hi,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_pow,Real.sq_sqrt (directionLengthSq_nonneg v)]

set_option maxHeartbeats 1300000 in
theorem det_jointTrimmedConstraintGram_eq_projectiveScales (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (l r : Fin (n+1) → ℂ) (hl : l (Fin.last n)=1) (hr : r (Fin.last n)=1) :
    let L := normalizedGaussianDirection l
    let R := normalizedGaussianDirection r
    (jointTrimmedConstraintMatrix S l r*(jointTrimmedConstraintMatrix S l r)ᴴ).det=
      (((directionLengthSq l*directionLengthSq r)^n/2:ℝ):ℂ)*
        (jointFullConstraintGram S L R).adjugate.trace := by
  intro L R
  let a := Real.sqrt (directionLengthSq l)
  let b := Real.sqrt (directionLengthSq r)
  let d := directionLengthSq l
  let e := directionLengthSq r
  have hL : l≠0 := fun h ↦ by rw [h,Pi.zero_apply] at hl; exact zero_ne_one hl
  have hR : r≠0 := fun h ↦ by rw [h,Pi.zero_apply] at hr; exact zero_ne_one hr
  have hD : 0<d := lt_of_le_of_ne (directionLengthSq_nonneg _) (fun h ↦ hL ((directionLengthSq_eq_zero_iff _).mp h.symm))
  have hE : 0<e := lt_of_le_of_ne (directionLengthSq_nonneg _) (fun h ↦ hR ((directionLengthSq_eq_zero_iff _).mp h.symm))
  have hScaleL : (a:ℂ) • L=l := sqrt_directionLengthSq_smul_normalizedGaussianDirection l hL
  have hScaleR : (b:ℂ) • R=r := sqrt_directionLengthSq_smul_normalizedGaussianDirection r hR
  have hRn : R (Fin.last n)≠0 := by
    intro h
    have hh := congrFun hScaleR (Fin.last n)
    rw [Pi.smul_apply,smul_eq_mul,h,mul_zero,hr] at hh
    exact zero_ne_one hh
  have hNormL : ‖(a:ℂ)‖^2=d := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hD.le]
  have hNormR : ‖(b:ℂ)‖^2=e := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hE.le]
  have hG := det_jointTrimmedConstraintGram_mul_lengths S L R hRn
  rw [show directionLengthSq L=1 from directionLengthSq_normalizedGaussianDirection hL,
    show directionLengthSq R=1 from directionLengthSq_normalizedGaussianDirection hR,
    show ‖R (Fin.last n)‖^2=e⁻¹ from norm_normalizedGaussianDirection_pin_sq r (Fin.last n) hr,
    show (1:ℝ)+1=2 by norm_num,Complex.ofReal_ofNat] at hG
  conv_lhs => rw [← hScaleL,← hScaleR,det_jointTrimmedConstraintGram_smul,hNormL,hNormR]
  change _ = (((d*e)^n/2:ℝ):ℂ)*(jointFullConstraintGram S L R).adjugate.trace
  have heC : (e:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hE.ne'
  have h2 : (2:ℂ)≠0 := by norm_num
  rw [show (jointTrimmedConstraintMatrix S L R*(jointTrimmedConstraintMatrix S L R)ᴴ).det =
      (jointFullConstraintGram S L R).adjugate.trace * ((e⁻¹:ℝ):ℂ) / 2 from
    (eq_div_iff h2).mpr hG]
  push_cast
  rw [pow_succ]
  field_simp [heC]
  ring

theorem norm_pinnedOverlap_sq_eq_normalized (l r : Fin (n+1) → ℂ)
    (hL : l≠0) (hR : r≠0) :
    ‖∑ j,l j*r j‖^2 =
      directionLengthSq l*directionLengthSq r*
        ‖∑ j, normalizedGaussianDirection l j*normalizedGaussianDirection r j‖^2 := by
  let a := Real.sqrt (directionLengthSq l)
  let b := Real.sqrt (directionLengthSq r)
  let L := normalizedGaussianDirection l
  let R := normalizedGaussianDirection r
  have hL' : (a:ℂ) • L=l := sqrt_directionLengthSq_smul_normalizedGaussianDirection l hL
  have hR' : (b:ℂ) • R=r := sqrt_directionLengthSq_smul_normalizedGaussianDirection r hR
  have h (j : Fin (n+1)) :
      l j*r j=(a:ℂ)*(b:ℂ)*(L j*R j) := by
    rw [← congrFun hL' j,← congrFun hR' j,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  simp_rw [h,← Finset.mul_sum,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change a^2*b^2*‖∑ j,L j*R j‖^2=_
  unfold a b
  rw [Real.sq_sqrt (directionLengthSq_nonneg _),Real.sq_sqrt (directionLengthSq_nonneg _)]

theorem jointAffineSpectralNumerator_mul_lengths (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (l r : Fin (n+1) → ℂ) (hl : l (Fin.last n)=1) (hr : r (Fin.last n)=1)
    (hL : l ᵥ*Y=0) (hR : Y*ᵥr=0) :
    ‖Y.charpoly.coeff 1‖^2*‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖^2*
      (directionLengthSq l*directionLengthSq r)=
      (jointAdjugateFrobeniusSq Y)^2*
        ‖∑ j,normalizedGaussianDirection l j*normalizedGaussianDirection r j‖^2 := by
  have hL' : l≠0 := fun h ↦ by rw [h,Pi.zero_apply] at hl; exact zero_ne_one hl
  have hR' : r≠0 := fun h ↦ by rw [h,Pi.zero_apply] at hr; exact zero_ne_one hr
  rw [norm_charpoly_coeff_one_eq_pinnedOverlap_mul_minor Y l r hl hr hL hR,mul_pow,
    norm_pinnedOverlap_sq_eq_normalized l r hL' hR',
    jointAdjugateFrobeniusSq_eq_pinnedMinor Y l r hl hr hL hR]
  ring

end NHBandPoisson
