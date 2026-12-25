module

public import NHBandPoisson.GinibreRowConstraintGramBound
public import NHBandPoisson.GinibreBorderedDeterminantBound

/-! The determinant of the constraint covariance controls the
weighted closing density relative to additive closure. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem det_re_one_add_ge_one_of_posSemidef {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    1≤((1:Matrix I I ℂ)+A).det.re := by
  let u := hA.isHermitian.eigenvectorUnitary
  let U := u.val
  let eig := hA.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i ↦ ((1+eig i:ℝ):ℂ))
  have hE : (1:Matrix I I ℂ)+A=U*D*Uᴴ := by
    have hD : D=1+Matrix.diagonal (fun i ↦ (eig i:ℂ)) := by
      ext i j
      by_cases h : i=j <;> simp [D,h]
    rw [hD,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
      complexUnitary_mul_conjTranspose u]
    have h := hA.isHermitian.spectral_theorem.symm
    change U*Matrix.diagonal (fun i ↦ (eig i:ℂ))*Uᴴ=A at h
    rw [h]
  have hDet : U.det*Uᴴ.det=1 := by
    rw [← Matrix.det_mul,complexUnitary_mul_conjTranspose u,Matrix.det_one]
  rw [hE,Matrix.det_mul,Matrix.det_mul,mul_right_comm,hDet,one_mul,
    Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]
  simpa using (Finset.prod_le_prod₀ (s:=Finset.univ)
    (f:=fun _ : I ↦ (1:ℝ)) (g:=fun i ↦ 1+eig i) (fun _ _ ↦ zero_le_one)
    (fun i _ ↦ le_add_of_nonneg_right (hA.eigenvalues_nonneg i)))

omit [Fintype J] [DecidableEq J] in
theorem det_re_le_det_re_of_posDef_sub_posSemidef {A B : Matrix I I ℂ}
    (hA : A.PosDef) (hAB : (B-A).PosSemidef) : A.det.re≤B.det.re := by
  let T := CFC.sqrt A
  have hT : T*T=A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hT' : Tᴴ=T := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hTi : (T⁻¹)ᴴ=T⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv,hT']
  have hU : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit)
  let C := T⁻¹*(B-A)*T⁻¹
  have hC : C.PosSemidef := by
    simpa only [C,hTi] using hAB.mul_mul_conjTranspose_same T⁻¹
  have hE : T*(1+C)*T=B := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,hT]
    have hV : T*C*T=B-A := by
      unfold C
      rw [← Matrix.mul_assoc T (T⁻¹*(B-A)) T⁻¹,← Matrix.mul_assoc T T⁻¹ (B-A),
        Matrix.mul_nonsing_inv _ hU,Matrix.one_mul,Matrix.mul_assoc _ T⁻¹ T,
        Matrix.nonsing_inv_mul _ hU,Matrix.mul_one]
    rw [hV,add_sub_cancel]
  have hDet : B.det=A.det*(1+C).det := by
    rw [← hE,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hT]
  have hAi : A.det.im=0 := (Complex.nonneg_iff.mp hA.det_pos.le).2.symm
  have hAr : 0≤A.det.re := (Complex.nonneg_iff.mp hA.det_pos.le).1
  rw [hDet,Complex.mul_re,hAi,zero_mul,sub_zero]
  exact (le_mul_of_one_le_right hAr (det_re_one_add_ge_one_of_posSemidef hC))

theorem ginibreRowConstraintCovariance_det_lower [Nonempty J]
    (K : Matrix J J ℂ) (E : J → Matrix I I ℂ) {c : ℝ} (hc : 0<c)
    (hK : (K-(c:ℂ) • 1).PosSemidef) (hE : IsUnit (∑ i, E i)) :
    let M := ((Fintype.card J:ℂ)⁻¹) • (∑ i, E i)
    (c*(Fintype.card J:ℝ))^(Fintype.card I)*‖M.det‖^2 ≤
      (gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ))
        (ginibreRowConstraintMatrix E)).det.re := by
  intro M
  let L := (Fintype.card J:ℝ)
  let D := (((c*L:ℝ):ℂ) • (Mᴴ*M))
  have hL : 0<L := by unfold L; exact_mod_cast Fintype.card_pos
  have hM : IsUnit M := by
    have hS : IsUnit ((Fintype.card J:ℂ)⁻¹) := isUnit_iff_ne_zero.mpr
      (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
    apply (Matrix.isUnit_iff_isUnit_det M).mpr
    change IsUnit ((((Fintype.card J:ℂ)⁻¹) • (∑ i, E i)).det)
    rw [Matrix.det_smul]
    exact (hS.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp hE)
  have hP : D.PosDef := by
    change (((c*L:ℝ):ℂ) • (Mᴴ*M)).PosDef
    have hPD := Matrix.PosDef.conjTranspose_mul_self M (Matrix.mulVec_injective_iff_isUnit.mpr hM)
    exact hPD.smul (by exact_mod_cast mul_pos hc hL)
  have hD : D.det.re=(c*L)^(Fintype.card I)*‖M.det‖^2 := by
    change ((((c*L:ℝ):ℂ) • (Mᴴ*M))).det.re=_
    rw [Matrix.det_smul,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,det_re_adjoint_mul_self]
  rw [← hD]
  apply det_re_le_det_re_of_posDef_sub_posSemidef hP
  simpa only [D,L,Complex.ofReal_mul,Complex.ofReal_natCast] using
    ginibreRowConstraintCovariance_ge_gram_mean K E hc.le hK

end NHBandPoisson
