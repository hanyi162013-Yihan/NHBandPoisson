module

public import NHBandPoisson.JointProjectiveGramFactors
public import NHBandPoisson.JointAffineGaussianFibre
public import NHBandPoisson.RankOneDetAdjugate

/-! The joint spectral weight in unit projective coordinates. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate MatrixOrder

namespace NHBandPoisson

variable {n : ℕ}

theorem directionLengthSq_pos_of_pin (v : Fin (n+1) → ℂ) (h : v (Fin.last n)=1) :
    0<directionLengthSq v := by
  refine lt_of_le_of_ne (directionLengthSq_nonneg _) ?_
  intro hz
  have hv := (directionLengthSq_eq_zero_iff v).mp hz.symm
  rw [hv,Pi.zero_apply] at h
  exact zero_ne_one h

theorem directionLengthSq_conj {I : Type*} [Fintype I] (v : I → ℂ) :
    directionLengthSq (fun j ↦ conj (v j))=directionLengthSq v := by
  simp only [directionLengthSq, Complex.norm_conj]

theorem det_add_normalizedPinnedOuter_eq_minor (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (l r : Fin (n+1) → ℂ) (hl : l (Fin.last n)=1) (hr : r (Fin.last n)=1)
    (hL : l ᵥ*Y=0) (hR : Y*ᵥr=0) :
    let L := normalizedGaussianDirection l
    let R := normalizedGaussianDirection r
    (Y+Matrix.vecMulVec (fun j ↦ conj (L j)) (fun j ↦ conj (R j))).det=
      ((Real.sqrt (directionLengthSq l)*Real.sqrt (directionLengthSq r):ℝ):ℂ)*
        Y.adjugate (Fin.last n) (Fin.last n) := by
  intro L R
  let d := Y.adjugate (Fin.last n) (Fin.last n)
  let a := Real.sqrt (directionLengthSq l)
  let b := Real.sqrt (directionLengthSq r)
  have hl0 : l≠0 := fun hz ↦ by rw [hz,Pi.zero_apply] at hl; exact zero_ne_one hl
  have hr0 : r≠0 := fun hz ↦ by rw [hz,Pi.zero_apply] at hr; exact zero_ne_one hr
  have hdet : Y.det=0 := by
    by_contra hd
    exact hr0 ((Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr hd)))
      (hR.trans (Matrix.mulVec_zero _).symm))
  have hAdj : Y.adjugate=d • Matrix.vecMulVec r l := by
    ext i j
    rw [jointAdjugate_apply_eq_pinned_lines Y l r (Fin.last n) hl hr hL hR i j,
      Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    exact mul_comm _ _
  have hInner (v : Fin (n+1) → ℂ) (hv : v≠0) :
      v ⬝ᵥ (fun j ↦ conj (normalizedGaussianDirection v j))=
        (Real.sqrt (directionLengthSq v):ℂ) := by
    let V := normalizedGaussianDirection v
    change v ⬝ᵥ (fun j ↦ conj (V j))=_
    have hScale : (Real.sqrt (directionLengthSq v):ℂ) • V=v :=
      sqrt_directionLengthSq_smul_normalizedGaussianDirection v hv
    calc
      _=(((Real.sqrt (directionLengthSq v):ℂ) • V) ⬝ᵥ (fun j ↦ conj (V j))) :=
        congrArg (fun x ↦ x ⬝ᵥ (fun j ↦ conj (V j))) hScale.symm
      _=_ := ?_
    rw [smul_dotProduct]
    change (Real.sqrt (directionLengthSq v):ℂ) * (∑ j,V j*conj (V j))=_
    rw [sum_mul_conj_eq_norm_sq,show ∑ j,‖V j‖^2=1 from
      directionLengthSq_normalizedGaussianDirection hv,Complex.ofReal_one,mul_one]
  have hAction : Y.adjugate*ᵥ(fun j ↦ conj (L j))=((d*(a:ℂ)) • r) := by
    rw [hAdj,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,hInner l hl0]
    funext j
    change d*(r j*(a:ℂ))=d*(a:ℂ)*r j
    ring
  rw [det_add_vecMulVec_eq_adjugate,hdet,zero_add,hAction,dotProduct_smul,
    dotProduct_comm (fun j ↦ conj (R j)),hInner r hr0]
  change (d*(a:ℂ))*(b:ℂ)=(↑(a*b):ℂ)*d
  push_cast
  ring

theorem norm_det_add_normalizedPinnedOuter_sq (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (l r : Fin (n+1) → ℂ) (hl : l (Fin.last n)=1) (hr : r (Fin.last n)=1)
    (hL : l ᵥ*Y=0) (hR : Y*ᵥr=0) :
    let L := normalizedGaussianDirection l
    let R := normalizedGaussianDirection r
    ‖(Y+Matrix.vecMulVec (fun j ↦ conj (L j)) (fun j ↦ conj (R j))).det‖^2=
      jointAdjugateFrobeniusSq Y := by
  intro L R
  rw [det_add_normalizedPinnedOuter_eq_minor Y l r hl hr hL hR,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,
    Real.sq_sqrt (directionLengthSq_nonneg l),Real.sq_sqrt (directionLengthSq_nonneg r),
    adjugate_diag_last_eq_castSuccMinor,
    jointAdjugateFrobeniusSq_eq_pinnedMinor Y l r hl hr hL hR]

theorem jointTrimmedConstraintGram_det_re_pos (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    (l r : Fin (n+1) → ℂ) (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) :
    (jointTrimmedConstraintMatrix S l r*(jointTrimmedConstraintMatrix S l r)ᴴ).det.re>0 := by
  let B := jointConstraintGraphMatrix S hS l r
  rw [det_jointTrimmedConstraintGram_eq_graphVolume S hS l r hl hr]
  apply mul_pos
  · exact sq_pos_of_pos (norm_pos_iff.mpr (isUnit_iff_ne_zero.mp
      (LinearEquiv.isUnit_det' (jointPathPivotAction l r hl hr))))
  · obtain ⟨Q,T,_,_,hT,ht⟩ := exists_orthonormal_column_factor B
        (jointConstraintGraph_gram_det_ne_zero S hS l r)
    change 0<(Bᴴ*B).det.re
    rw [← hT,Matrix.det_mul,Matrix.det_conjTranspose]
    change 0<(conj T.det*T.det).re
    rw [mul_comm,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr ht)

noncomputable def jointNormalizedConstraintVolume (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (l r : Fin (n+1) → ℂ) : ℝ :=
  (jointFullConstraintGram S l r).adjugate.trace.re / 2

theorem jointProjectiveSpectralWeight_eq (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (Y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (l r : Fin (n+1) → ℂ) (hl : l (Fin.last n)=1) (hr : r (Fin.last n)=1)
    (hL : l ᵥ*Y=0) (hR : Y*ᵥr=0) :
    let L := normalizedGaussianDirection l
    let R := normalizedGaussianDirection r
    let C := jointTrimmedConstraintMatrix S l r
    jointAffineSpectralNumerator Y / (C*Cᴴ).det.re =
      (directionLengthSq l)⁻¹^(n+1)*(directionLengthSq r)⁻¹^(n+1) *
        (‖(Y+Matrix.vecMulVec (fun j ↦ conj (L j)) (fun j ↦ conj (R j))).det‖^4 *
          ‖∑ j,L j*R j‖^2 / jointNormalizedConstraintVolume S L R) := by
  intro L R C
  let d := directionLengthSq l
  let e := directionLengthSq r
  have hd : 0<d := directionLengthSq_pos_of_pin l hl
  have he : 0<e := directionLengthSq_pos_of_pin r hr
  have hdet : (C*Cᴴ).det.re=(d*e)^n*jointNormalizedConstraintVolume S L R := by
    have h := congrArg Complex.re (det_jointTrimmedConstraintGram_eq_projectiveScales S l r hl hr)
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    rw [h]
    unfold jointNormalizedConstraintVolume
    ring
  have hnum : jointAffineSpectralNumerator Y*(d*e)=
      (jointAdjugateFrobeniusSq Y)^2*‖∑ j,L j*R j‖^2 :=
    jointAffineSpectralNumerator_mul_lengths Y l r hl hr hL hR
  have hf : ‖(Y+Matrix.vecMulVec (fun j ↦ conj (L j)) (fun j ↦ conj (R j))).det‖^4=
       (jointAdjugateFrobeniusSq Y)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul, norm_det_add_normalizedPinnedOuter_sq Y l r hl hr hL hR]
  rw [hdet,hf,← hnum]
  have hd' : d*e≠0 := mul_ne_zero hd.ne' he.ne'
  change _=d⁻¹^(n+1)*e⁻¹^(n+1)*_
  rw [← mul_pow,← mul_inv,pow_succ,inv_pow,mul_inv_rev,div_eq_mul_inv,mul_inv_rev]
  field_simp [hd.ne',he.ne']

end NHBandPoisson
