module

public import NHBandPoisson.OpenJointScalarRotation
public import NHBandPoisson.JointConstraintCoarea

/-! Block rotations intertwine both line actions and preserve the
full Gram determinant on the space of independent constraints. -/

@[expose] public section

open scoped Matrix BigOperators ComplexConjugate

namespace NHBandPoisson

variable {n W L : ℕ}

def jointConstraintActionRotation (V U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Matrix (JointFullActionIndex n) (JointFullActionIndex n) ℂ :=
  Matrix.fromBlocks Vᴴ 0 0 Uᵀ

theorem jointConstraintActionRotation_star_mul (V U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hV : V*Vᴴ=1) (hU : Uᴴ*U=1) :
    (jointConstraintActionRotation V U)ᴴ*jointConstraintActionRotation V U=1 := by
  have hT : (Uᵀ)ᴴ*Uᵀ=1 :=
    mul_eq_one_comm.mp (transpose_mul_conjTranspose_eq_one U hU)
  unfold jointConstraintActionRotation
  rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  simp [hV,hT,Matrix.fromBlocks_one]

theorem jointFullConstraintMatrix_openJointScalarRotation (hW : 0<W) (hL : 0<L)
    (V U : Fin L → Matrix (Fin W) (Fin W) ℂ)
    (hV : ∀ b,(V b)ᴴ*V b=1) (hU : ∀ b,U b*(U b)ᴴ=1)
    (l r : Fin (OpenJointScalarCount W L+1) → ℂ) :
    let S := openJointScalarSupport hW hL
    let A := openScalarBlockDiagonal hW hL V
    let B := openScalarBlockDiagonal hW hL U
    jointFullConstraintMatrix S (l ᵥ* A) (Bᴴ*ᵥr)*openJointScalarRotation hW hL V U =
      jointConstraintActionRotation A B*jointFullConstraintMatrix S l r := by
  intro S A B
  have hA : Aᴴ*A=1 := openScalarBlockDiagonal_star_mul hW hL V hV
  have hB : B*Bᴴ=1 := mul_eq_one_comm.mp
    (openScalarBlockDiagonal_star_mul hW hL U (fun b ↦ mul_eq_one_comm.mp (hU b)))
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    jointFullConstraintMatrix_mulVec,jointFullConstraintMatrix_mulVec,
    jointMatrixOfEntries_mulVec_openJointScalarRotation hW hL V U,
    jointConstraintActionRotation,Matrix.fromBlocks_mulVec]
  have hR (x y : Fin (OpenJointScalarCount W L+1) → ℂ) :
      (Sum.elim x y) ∘ Sum.inl=x := rfl
  have hL' (x y : Fin (OpenJointScalarCount W L+1) → ℂ) :
      (Sum.elim x y) ∘ Sum.inr=y := rfl
  simp only [hR,hL',Matrix.zero_mulVec,add_zero,zero_add,Matrix.mulVec_transpose]
  have hright : (Aᴴ*jointMatrixOfEntries S v*B)*ᵥ(Bᴴ*ᵥr)=Aᴴ*ᵥ(jointMatrixOfEntries S v*ᵥr) := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc (Aᴴ*jointMatrixOfEntries S v),hB,Matrix.mul_one,
      Matrix.mulVec_mulVec]
  have hleft : (l ᵥ* A) ᵥ* (Aᴴ*jointMatrixOfEntries S v*B)=(l ᵥ*jointMatrixOfEntries S v) ᵥ* B := by
    rw [Matrix.vecMul_vecMul,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp hA,Matrix.one_mul,
      Matrix.vecMul_vecMul]
  rw [hright,hleft]

theorem trace_adjugate_jointFullConstraintGram_open_rotation (hW : 0<W) (hL : 0<L)
    (V U : Fin L → Matrix (Fin W) (Fin W) ℂ)
    (hV : ∀ b,(V b)ᴴ*V b=1) (hU : ∀ b,(U b)ᴴ*U b=1)
    (l r : Fin (OpenJointScalarCount W L+1) → ℂ) :
    let S := openJointScalarSupport hW hL
    let A := openScalarBlockDiagonal hW hL V
    let B := openScalarBlockDiagonal hW hL U
    (jointFullConstraintGram S (l ᵥ* A) (Bᴴ*ᵥr)).adjugate.trace=
      (jointFullConstraintGram S l r).adjugate.trace := by
  intro S A B
  let C := jointFullConstraintMatrix S l r
  let C' := jointFullConstraintMatrix S (l ᵥ* A) (Bᴴ*ᵥr)
  let R := jointConstraintActionRotation A B
  let T := openJointScalarRotation hW hL V U
  have hV' (b : Fin L) : V b*(V b)ᴴ=1 := mul_eq_one_comm.mp (hV b)
  have hU' (b : Fin L) : U b*(U b)ᴴ=1 := mul_eq_one_comm.mp (hU b)
  have hT : T*Tᴴ=1 := mul_eq_one_comm.mp (openJointScalarRotation_star_mul hW hL V U hV' hU)
  have hR : Rᴴ*R=1 := jointConstraintActionRotation_star_mul _ _
    (mul_eq_one_comm.mp (openScalarBlockDiagonal_star_mul hW hL V hV))
    (openScalarBlockDiagonal_star_mul hW hL U hU)
  have hA : C'*T=R*C := jointFullConstraintMatrix_openJointScalarRotation hW hL V U hV hU' l r
  have h : C'=R*C*Tᴴ := by rw [← hA,Matrix.mul_assoc,hT,Matrix.mul_one]
  change (C'*C'ᴴ).adjugate.trace=(C*Cᴴ).adjugate.trace
  rw [h,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hG : (R*C*Tᴴ)*(T*(Cᴴ*Rᴴ))=R*(C*Cᴴ)*Rᴴ := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ T,mul_eq_one_comm.mp hT,Matrix.one_mul]
  rw [hG,trace_adjugate_unitary_conjugation _ R hR]

end NHBandPoisson
