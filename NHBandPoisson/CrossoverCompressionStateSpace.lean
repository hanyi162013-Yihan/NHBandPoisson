module

public import NHBandPoisson.CrossoverDeterminantStateSpace

/-! The state transition can be adjoined to the normalized normal border
before estimating the principal minor. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem ginibreRectangularEnergy_submatrix_equiv {I J K L : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] (A : Matrix I J ℂ)
    (i : K≃I) (j : L≃J) :
    ginibreRectangularEnergy (A.submatrix i j)=ginibreRectangularEnergy A := by
  unfold ginibreRectangularEnergy
  calc
    _ = ∑ a : L, ∑ b : I, ‖A b (j a)‖^2 :=
      Finset.sum_congr rfl (fun a _ ↦ Equiv.sum_comp i (fun b ↦ ‖A b (j a)‖^2))
    _ = _ := Equiv.sum_comp j (fun a ↦ ∑ b : I, ‖A b a‖^2)


set_option maxHeartbeats 2000000 in
theorem norm_det_ginibreCompression_mul_state_det_le
    {I F J T : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
    (A E₀ E₁ : Matrix I I ℂ) (U : ComplexUnitary I) (e : F⊕J≃I) (ω : ℂ)
    (B : Matrix I T ℂ) (C S : Matrix T I ℂ) (M : Matrix T T ℂ)
    (hA : IsUnit A.det) (hMS : M*S=C)
    (hE : ω • E₁=B*S) :
    ‖M.det‖ * ‖((U.valᴴ*(A+ω • (E₀+E₁))*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
      ‖A.det‖*Real.exp (‖ω‖*‖(A⁻¹*E₀).trace‖+(M-1).trace.re+
        ((2+‖A⁻¹‖^2)*(Fintype.card F:ℝ)+
          ‖ω‖^2*‖A⁻¹‖^2*ginibreComplexFrobeniusSq E₀+
          ‖A⁻¹‖^2*ginibreRectangularEnergy B+ginibreRectangularEnergy C+
          ginibreComplexFrobeniusSq (M-1))/2) := by
  let A' := A.submatrix e e
  let E' := E₀.submatrix e e
  let E₁' := E₁.submatrix e e
  let U' := ginibreUnitaryReindex e.symm U
  let X := ginibreNormalizedBorderMain A' E' (ginibreNormalFrame U') ω
  let E₂ := ginibreNormalizedBorderReset (F:=F) A' E₁' ω
  let B₁ := B.submatrix e id
  let C₁ := C.submatrix id e
  let S₁ := S.submatrix id e
  let B' := Matrix.fromRows (0:Matrix F T ℂ) (A'⁻¹*B₁)
  let C' := Matrix.fromCols (0:Matrix T F ℂ) C₁
  let S' := Matrix.fromCols (0:Matrix T F ℂ) S₁
  have hA' : IsUnit A'.det := by simpa only [A',Matrix.det_submatrix_equiv_self] using hA
  have hInv : ‖A'⁻¹‖=‖A⁻¹‖ := by
    simp only [A',Matrix.inv_submatrix_equiv,ginibreL2OperatorNorm_submatrix_equiv]
  have hMS' : M*S'=C' := by
    have hAux : M*S₁=C₁ := by
      change M.submatrix id (Equiv.refl T) * S.submatrix (Equiv.refl T) e = _
      rw [Matrix.submatrix_mul_equiv,hMS]
    simp only [S',C',Matrix.mul_fromCols,Matrix.mul_zero,hAux]
  have hB' : B'*S'=E₂ := by
    have hAux : B₁*S₁=ω • E₁' := by
      change B.submatrix e (Equiv.refl T) * S.submatrix (Equiv.refl T) e = _
      rw [Matrix.submatrix_mul_equiv,← hE]
      rfl
    simp only [B',S',E₂,ginibreNormalizedBorderReset,Matrix.fromRows_mul_fromCols,
      Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc,hAux,Matrix.mul_smul]
  have hTrace : X.trace.re≤‖ω‖*‖(A⁻¹*E₀).trace‖ := by
    unfold X
    rw [trace_ginibreNormalizedBorderMain,Complex.add_re,Complex.neg_re,Complex.natCast_re]
    have h : (A'⁻¹*E').trace=(A⁻¹*E₀).trace := by
      simp only [A',E',Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv]
    rw [h]
    have hh := Complex.re_le_norm (ω*(A⁻¹*E₀).trace)
    rw [norm_mul] at hh
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) (Fintype.card F)]
  have hX : ginibreComplexFrobeniusSq X≤
      (2+‖A⁻¹‖^2)*(Fintype.card F:ℝ)+‖ω‖^2*‖A⁻¹‖^2*ginibreComplexFrobeniusSq E₀ := by
    simpa only [X,hInv,E',ginibreComplexFrobeniusSq_submatrix_equiv] using
      ginibreComplexFrobeniusSq_ginibreNormalizedBorderMain_le A' E' U' ω
  have hBF : ginibreRectangularEnergy B'≤‖A⁻¹‖^2*ginibreRectangularEnergy B := by
    have hEnergy : ginibreRectangularEnergy B₁=ginibreRectangularEnergy B :=
      ginibreRectangularEnergy_submatrix_equiv B e (Equiv.refl T)
    have he : ginibreRectangularEnergy B'=ginibreRectangularEnergy (A'⁻¹*B₁) := by
      unfold ginibreRectangularEnergy B'
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [Fintype.sum_sum_type]
      simp
    rw [he,← hInv,← hEnergy]
    exact ginibreRectangularEnergy_mul_le _ _
  have hCF : ginibreRectangularEnergy C'=ginibreRectangularEnergy C := by
    have hEnergy : ginibreRectangularEnergy C₁=ginibreRectangularEnergy C :=
      ginibreRectangularEnergy_submatrix_equiv C (Equiv.refl T) e
    simpa [ginibreRectangularEnergy,C',Matrix.fromCols,Fintype.sum_sum_type] using hEnergy
  have hBound := norm_det_mul_one_add_state_feedback_le X B' C' M S' hMS'
  rw [hB',hCF] at hBound
  have hFinal : ‖M.det‖ * ‖((1:Matrix (F⊕(F⊕J)) (F⊕(F⊕J)) ℂ)+X+E₂).det‖≤
      Real.exp (‖ω‖*‖(A⁻¹*E₀).trace‖+(M-1).trace.re+
        ((2+‖A⁻¹‖^2)*(Fintype.card F:ℝ)+
          ‖ω‖^2*‖A⁻¹‖^2*ginibreComplexFrobeniusSq E₀+
          ‖A⁻¹‖^2*ginibreRectangularEnergy B+ginibreRectangularEnergy C+
          ginibreComplexFrobeniusSq (M-1))/2) :=
    hBound.trans (Real.exp_le_exp.mpr (by linarith only [hTrace,hX,hBF]))
  have hh := mul_le_mul_of_nonneg_left hFinal (norm_nonneg A'.det)
  rw [mul_left_comm ‖A'.det‖ ‖M.det‖, ← norm_det_ginibreNormalCompression_eq A' E' E₁' U' ω hA'] at hh
  have hU : U'.val=U.val.submatrix e e := rfl
  have hEq : A'+ω • (E'+E₁')=(A+ω • (E₀+E₁)).submatrix e e := rfl
  simpa only [hU,hEq,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_submatrix,A',Matrix.det_submatrix_equiv_self] using hh

set_option maxHeartbeats 2000000 in
theorem norm_det_ginibreCompression_le_state_feedback
    {I F J T : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
    (A E₀ E₁ : Matrix I I ℂ) (U : ComplexUnitary I) (e : F⊕J≃I) (ω : ℂ)
    (B : Matrix I T ℂ) (C S : Matrix T I ℂ) (M : Matrix T T ℂ)
    (hA : IsUnit A.det) (hM : M.det=1) (hMS : M*S=C)
    (hE : ω • E₁=B*S) :
    ‖((U.valᴴ*(A+ω • (E₀+E₁))*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
      ‖A.det‖*Real.exp (‖ω‖*‖(A⁻¹*E₀).trace‖+(M-1).trace.re+
        ((2+‖A⁻¹‖^2)*(Fintype.card F:ℝ)+
          ‖ω‖^2*‖A⁻¹‖^2*ginibreComplexFrobeniusSq E₀+
          ‖A⁻¹‖^2*ginibreRectangularEnergy B+ginibreRectangularEnergy C+
          ginibreComplexFrobeniusSq (M-1))/2) := by
  simpa only [hM,norm_one,one_mul] using
    norm_det_ginibreCompression_mul_state_det_le A E₀ E₁ U e ω B C S M hA hMS hE

end NHBandPoisson
