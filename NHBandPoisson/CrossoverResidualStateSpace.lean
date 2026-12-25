module

public import NHBandPoisson.CrossoverCompressionStateSpace
public import NHBandPoisson.GinibreResidualBlockNorms

/-! The upper and lower residual blocks use the same complex grade.
They can be linearized together, assigning that grade only to the
coupling which contains the sparse residual. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 2000000 in
theorem norm_det_ginibreResidualCompression_le_state_feedback
    {I F J : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype J] [DecidableEq J]
    (A : Matrix (I⊕I) (I⊕I) ℂ) (E L R Q S : Matrix I I ℂ)
    (U : ComplexUnitary (I⊕I)) (e : F⊕J≃I⊕I) (ω : ℂ)
    (hA : IsUnit A.det) (hQ : (1-Q).det=1) (hTr : Q.trace=0)
    (hS : (1-Q)*S=R) :
    ‖((U.valᴴ*(A+ω • ginibreResidualOffDiagonal (E+L*S))*U.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
      ‖A.det‖*Real.exp (‖ω‖*‖(A⁻¹*ginibreResidualOffDiagonal E).trace‖+
        ((2+‖A⁻¹‖^2)*(Fintype.card F:ℝ))/2+
        ‖ω‖^2*‖A⁻¹‖^2*ginibreComplexFrobeniusSq E+
        (1+‖A⁻¹‖^2)*(‖ω‖^2*ginibreComplexFrobeniusSq L+ginibreComplexFrobeniusSq R)/2+
        ginibreComplexFrobeniusSq Q) := by
  let J₀ := (1:Matrix I I ℂ)-Q
  let Z := J₀ᴴ⁻¹*Lᴴ
  have hJ : IsUnit J₀.det := by unfold J₀; rw [hQ]; exact isUnit_one
  have hJ' : IsUnit J₀ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hJ.map (starRingEnd ℂ)
  have hZ : J₀ᴴ*Z=Lᴴ := by rw [show Z=J₀ᴴ⁻¹*Lᴴ from rfl,← Matrix.mul_assoc,
    J₀ᴴ.mul_nonsing_inv hJ',Matrix.one_mul]
  have hS' : S=J₀⁻¹*R := by
    rw [← hS,show (1-Q:Matrix I I ℂ)=J₀ from rfl,← Matrix.mul_assoc,J₀.nonsing_inv_mul hJ,
      Matrix.one_mul]
  have hR : Rᴴ*Z=(L*S)ᴴ := by
    rw [hS',Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_nonsing_inv]
    simp only [Z,Matrix.mul_assoc]
  let M := Matrix.fromBlocks J₀ 0 0 J₀ᴴ
  let B := Matrix.fromBlocks (ω • L) 0 0 Rᴴ
  let C := Matrix.fromBlocks (0:Matrix I I ℂ) R (-(ω • Lᴴ)) 0
  let T := Matrix.fromBlocks (0:Matrix I I ℂ) S (-(ω • Z)) 0
  have hM : M.det=1 := by
    simp only [M,Matrix.det_fromBlocks_zero₂₁,Matrix.det_conjTranspose,J₀,hQ,star_one,mul_one]
  have hM' : M-1=Matrix.fromBlocks (-Q) 0 0 (-Qᴴ) := by
    ext (i|i) (j|j) <;> simp [M,J₀,Matrix.sub_apply,Matrix.one_apply]
  have hMT : M*T=C := by
    simp only [M,T,C,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      zero_add,add_zero,Matrix.mul_neg,Matrix.mul_smul,smul_zero,neg_zero,hZ,show J₀*S=R from hS]
  have hBT : B*T=ω • ginibreResidualOffDiagonal (L*S) := by
    simp only [B,T,ginibreResidualOffDiagonal,Matrix.fromBlocks_multiply,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.mul_neg,
      Matrix.smul_mul,Matrix.mul_smul,hR,Matrix.fromBlocks_smul,smul_zero,neg_zero,smul_neg]
  have hTM : (M-1).trace.re=0 := by
    simp only [hM',ginibreTrace_fromBlocks,Matrix.trace_neg,Matrix.trace_conjTranspose,hTr,
      star_zero,neg_zero,add_zero,Complex.zero_re]
  have hBounds :
      ginibreRectangularEnergy B=‖ω‖^2*ginibreComplexFrobeniusSq L+ginibreComplexFrobeniusSq R ∧
      ginibreRectangularEnergy C=‖ω‖^2*ginibreComplexFrobeniusSq L+ginibreComplexFrobeniusSq R ∧
      ginibreComplexFrobeniusSq (M-1)=2*ginibreComplexFrobeniusSq Q := by
    have h₀ : ginibreRectangularEnergy (0:Matrix I I ℂ)=0 := by simp [ginibreRectangularEnergy]
    constructor
    · change ginibreRectangularEnergy B=‖ω‖^2*ginibreRectangularEnergy L+ginibreRectangularEnergy R
      simp only [B,ginibreRectangularEnergy_fromBlocks,ginibreRectangularEnergy_smul,
        ginibreRectangularEnergy_adjoint,h₀,zero_add,add_zero]
    · constructor
      · change ginibreRectangularEnergy C=‖ω‖^2*ginibreRectangularEnergy L+ginibreRectangularEnergy R
        simp only [C,ginibreRectangularEnergy_fromBlocks,ginibreRectangularEnergy_smul,
          ginibreRectangularEnergy_neg,ginibreRectangularEnergy_adjoint,h₀,zero_add,add_zero]
      · change ginibreRectangularEnergy (M-1)=2*ginibreRectangularEnergy Q
        simp only [hM',ginibreRectangularEnergy_fromBlocks,ginibreRectangularEnergy_neg,
          ginibreRectangularEnergy_adjoint,h₀,zero_add,add_zero,two_mul]
  rw [ginibreResidualOffDiagonal_add]
  apply (norm_det_ginibreCompression_le_state_feedback A _ _ U e ω B C T M hA hM hMT hBT.symm).trans
  rw [hTM,hBounds.1,hBounds.2.1,hBounds.2.2,ginibreComplexFrobeniusSq_residualOffDiagonal]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  ring_nf
  rfl

end NHBandPoisson
