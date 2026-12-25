module

public import NHBandPoisson.CrossoverResidualStateSpace
public import NHBandPoisson.CrossoverStateFeedbackScaling

/-! Large forward state transfers are paid through a diagonal determinant
factor. The strict Schur residual retains its quadratic reserve. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 4200000 in
theorem norm_det_ginibreResidualCompression_le_scaled_state_feedback
    {I F J : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype J] [DecidableEq J]
    (A : Matrix (I⊕I) (I⊕I) ℂ) (E L R Q S : Matrix I I ℂ)
    (Y : ComplexUnitary (I⊕I)) (e : F⊕J≃I⊕I) (ω : ℂ)
    (hA : IsUnit A.det) (hQ : (1-Q).det=1) (hDiag : ∀ i, Q i i=0)
    (hS : (1-Q)*S=R) (u : I → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1) :
    let D := Matrix.diagonal (fun i => (u i:ℂ))
    let n := (Finset.univ.filter (fun i => u i ≠ 1)).card
    (∏ i, u i)^2 *
      ‖((Y.valᴴ*(A+ω • ginibreResidualOffDiagonal (E+L*S))*Y.val).submatrix
        (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
      ‖A.det‖*Real.exp (‖ω‖*‖(A⁻¹*ginibreResidualOffDiagonal E).trace‖+
        ((2+‖A⁻¹‖^2)*(Fintype.card F:ℝ))/2+
        ‖ω‖^2*‖A⁻¹‖^2*ginibreComplexFrobeniusSq E+
        (1+‖A⁻¹‖^2)*(‖ω‖^2*ginibreComplexFrobeniusSq L+ginibreComplexFrobeniusSq (D*R))/2+
        ginibreComplexFrobeniusSq (D*Q)+n) := by
  intro D n
  let J₀ := (1:Matrix I I ℂ)-Q
  let Z := J₀ᴴ⁻¹*Lᴴ
  have hJ : IsUnit J₀.det := by unfold J₀; rw [hQ]; exact isUnit_one
  have hJ' : IsUnit J₀ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hJ.map (starRingEnd ℂ)
  have hZ : J₀ᴴ*Z=Lᴴ := by
    rw [show Z=J₀ᴴ⁻¹*Lᴴ from rfl,← Matrix.mul_assoc,J₀ᴴ.mul_nonsing_inv hJ',Matrix.one_mul]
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
  have hMT : M*T=C := by
    simp only [M,T,C,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      zero_add,add_zero,Matrix.mul_neg,Matrix.mul_smul,smul_zero,neg_zero,hZ,show J₀*S=R from hS]
  have hBT : B*T=ω • ginibreResidualOffDiagonal (L*S) := by
    simp only [B,T,ginibreResidualOffDiagonal,Matrix.fromBlocks_multiply,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.mul_neg,
      Matrix.smul_mul,Matrix.mul_smul,hR,Matrix.fromBlocks_smul,smul_zero,neg_zero,smul_neg]
  let a : I⊕I → ℝ := Sum.elim u (fun _ => 1)
  let b : I⊕I → ℝ := Sum.elim (fun _ => 1) u
  let U := Matrix.diagonal (fun i => (a i:ℂ))
  let V := Matrix.diagonal (fun i => (b i:ℂ))
  let Q₀ := Matrix.fromBlocks Q 0 0 Qᴴ
  have ha (i : I⊕I) : 0 < a i ∧ a i ≤ 1 := by rcases i with i | i; exact hu i; norm_num [a]
  have hb (i : I⊕I) : 0 < b i ∧ b i ≤ 1 := by rcases i with i | i; norm_num [b]; exact hu i
  have hU : U=Matrix.fromBlocks D 0 0 1 := by
    ext (i|i) (j|j) <;> simp [U,D,a,Matrix.diagonal,Matrix.one_apply]
  have hV : V=Matrix.fromBlocks 1 0 0 D := by
    ext (i|i) (j|j) <;> simp [V,D,b,Matrix.diagonal,Matrix.one_apply]
  have hM' : M=1-Q₀ := by
    ext (i|i) (j|j) <;>
      simp [M,Q₀,J₀,Matrix.sub_apply,Matrix.conjTranspose_sub,Matrix.one_apply]
  have hQ₀ (i : I⊕I) : Q₀ i i=0 := by
    rcases i with i | i <;> simp [Q₀,Matrix.conjTranspose_apply,hDiag]
  have hVdet : IsUnit V.det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      (fun i _ => Complex.ofReal_ne_zero.mpr (hb i).1.ne'))
  have hScaleDet : ‖U.det‖*‖V.det‖ = (∏ i, u i)^2 := by
    rw [hU,hV,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,one_mul,
      pow_two]
    have hd : ‖D.det‖ = ∏ i, u i := by
      rw [Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.norm_real,
        Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le)]
    rw [hd]
  have hD : Dᴴ=D := by ext i j; by_cases e : i=j <;> simp [D,Matrix.diagonal,e,eq_comm]
  have hB : B*V=Matrix.fromBlocks (ω • L) 0 0 (D*R)ᴴ := by
    rw [hV]
    simp only [B,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,
      add_zero,zero_add,Matrix.conjTranspose_mul,hD]
  have hC : U*C=Matrix.fromBlocks (0:Matrix I I ℂ) (D*R) (-(ω • Lᴴ)) 0 := by
    rw [hU]
    simp only [C,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,add_zero,zero_add]
  have hQscale : U*Q₀*V=Matrix.fromBlocks (D*Q) 0 0 (D*Q)ᴴ := by
    rw [hU,hV]
    simp only [Q₀,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,
      Matrix.one_mul,add_zero,zero_add,Matrix.conjTranspose_mul,hD]
  have h₀ : ginibreRectangularEnergy (0:Matrix I I ℂ)=0 := by simp [ginibreRectangularEnergy]
  have hBE : ginibreRectangularEnergy (B*V)=
      ‖ω‖^2*ginibreComplexFrobeniusSq L+ginibreComplexFrobeniusSq (D*R) := by
    change ginibreRectangularEnergy (B*V)=‖ω‖^2*ginibreRectangularEnergy L+ginibreRectangularEnergy (D*R)
    simp only [hB,ginibreRectangularEnergy_fromBlocks,ginibreRectangularEnergy_smul,
      ginibreRectangularEnergy_adjoint,h₀,zero_add,add_zero]
  have hCE : ginibreRectangularEnergy (U*C)=
      ‖ω‖^2*ginibreComplexFrobeniusSq L+ginibreComplexFrobeniusSq (D*R) := by
    change ginibreRectangularEnergy (U*C)=‖ω‖^2*ginibreRectangularEnergy L+ginibreRectangularEnergy (D*R)
    simp only [hC,ginibreRectangularEnergy_fromBlocks,ginibreRectangularEnergy_smul,
      ginibreRectangularEnergy_neg,ginibreRectangularEnergy_adjoint,h₀,zero_add,add_zero]
  have hQE : ginibreComplexFrobeniusSq (U*Q₀*V)=2*ginibreComplexFrobeniusSq (D*Q) := by
    change ginibreRectangularEnergy (U*Q₀*V)=2*ginibreRectangularEnergy (D*Q)
    simp only [hQscale,ginibreRectangularEnergy_fromBlocks,ginibreRectangularEnergy_adjoint,
      h₀,zero_add,add_zero,two_mul]
  have hCard : (Finset.univ.filter (fun i => a i*b i ≠ 1)).card=2*n := by
    rw [Finset.card_filter,Fintype.sum_sum_type,two_mul]
    simp only [a,b,Sum.elim_inl,Sum.elim_inr,mul_one,one_mul,n,Finset.card_filter]
  have hLoss := trace_and_frobenius_ginibreStateScaling Q₀ hQ₀ a b
    (fun i => ⟨(ha i).1.le,(ha i).2⟩) (fun i => ⟨(hb i).1.le,(hb i).2⟩)
  change ((U*(1-Q₀)*V-1).trace.re ≤ 0) ∧ _ at hLoss
  obtain ⟨hTrace,hEnergy⟩ := hLoss
  change ginibreComplexFrobeniusSq (U*(1-Q₀)*V-1) ≤ _+ginibreComplexFrobeniusSq (U*Q₀*V) at hEnergy
  rw [← hM'] at hTrace hEnergy
  rw [hCard,Nat.cast_mul,Nat.cast_ofNat,hQE] at hEnergy
  have hBound := norm_det_ginibreCompression_le_scaled_state_feedback A
    (ginibreResidualOffDiagonal E) (ginibreResidualOffDiagonal (L*S)) Y e ω B C T M hA hM hMT
    hBT.symm U V hVdet
  dsimp only at hBound
  rw [← ginibreResidualOffDiagonal_add,hScaleDet,hBE,hCE,ginibreComplexFrobeniusSq_residualOffDiagonal] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [hTrace,hEnergy])) (norm_nonneg _))

end NHBandPoisson
