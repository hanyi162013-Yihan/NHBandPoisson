module

public import NHBandPoisson.JointConstraintRotation
public import NHBandPoisson.ComplexKernelRotationEnergy
public import NHBandPoisson.JointProjectiveGaussianFibre

/-! Rotate a free-coordinate kernel graph to the two aligned constraints. -/

@[expose] public section

open scoped Matrix ComplexConjugate BigOperators

namespace NHBandPoisson

variable {I I' J : Type*} [Fintype I] [Fintype I'] [Fintype J]
  [DecidableEq I] [DecidableEq I'] [DecidableEq J]

omit [DecidableEq I] [DecidableEq I'] [DecidableEq J] in
theorem gram_kernelBasis_submatrix (B : Matrix I J ℂ) (e : I' ≃ I) :
    (B.submatrix e id)ᴴ*(B.submatrix e id)=Bᴴ*B := by
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

omit [DecidableEq I] [DecidableEq I'] in
theorem kernelCoordinateProjection_submatrix (B : Matrix I J ℂ) (e : I' ≃ I) :
    kernelCoordinateProjection (B.submatrix e id)=(kernelCoordinateProjection B).submatrix e e := by
  unfold kernelCoordinateProjection
  rw [gram_kernelBasis_submatrix,Matrix.conjTranspose_submatrix]
  let G := (Bᴴ*B)⁻¹
  change B.submatrix e id*G*Bᴴ.submatrix id e=(B*G*Bᴴ).submatrix e e
  have h : B.submatrix e id*G=(B*G).submatrix e id := by
    simpa only [Equiv.coe_refl,Matrix.submatrix_id_id] using
      Matrix.submatrix_mul_equiv B G e (Equiv.refl J) id
  rw [h]
  exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl J) _

omit [DecidableEq I] [DecidableEq I'] [DecidableEq J] in
theorem directionLengthSq_comp_equiv (v : I → ℂ) (e : I' ≃ I) :
    directionLengthSq (v ∘ e)=directionLengthSq v :=
  e.sum_comp (fun i ↦ ‖v i‖^2)

omit [DecidableEq I'] [DecidableEq J] [Fintype I'] [Fintype J] in
theorem jointAugmentedDetWeight_submatrix_unitary {n : ℕ}
    (Y V U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hV : Vᴴ*V=1) (hU : Uᴴ*U=1)
    (l r : Fin (n+1) → ℂ) :
    jointAugmentedDetWeight (Vᴴ*Y*U) (l ᵥ*V) (Uᴴ*ᵥr)=jointAugmentedDetWeight Y l r := by
  have hL : (fun i ↦ conj ((l ᵥ*V) i))=Vᴴ*ᵥ(fun j ↦ conj (l j)) := by
    funext i
    simp only [Matrix.mulVec,Matrix.vecMul,dotProduct,map_sum,map_mul,Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  have hR : (fun i ↦ conj ((Uᴴ*ᵥr) i))=(fun j ↦ conj (r j)) ᵥ*U := by
    funext i
    simp only [Matrix.mulVec,Matrix.vecMul,dotProduct,map_sum,map_mul,Matrix.conjTranspose_apply,
      Complex.star_def,Complex.conj_conj]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  unfold jointAugmentedDetWeight
  rw [hL,hR,← Matrix.mul_vecMulVec,← Matrix.vecMulVec_mul,← Matrix.mul_assoc,← Matrix.add_mul,← Matrix.mul_add,
    Matrix.det_mul,Matrix.det_mul,norm_mul,norm_mul,Matrix.det_conjTranspose,norm_star,
    norm_det_eq_one_of_mul_conjTranspose _ (mul_eq_one_comm.mp hV),
    norm_det_eq_one_of_mul_conjTranspose _ (mul_eq_one_comm.mp hU),one_mul,mul_one]

variable {W L : ℕ}

theorem openJointRotatedGraph_range (hW : 0<W) (hL : 0<L)
    (V U : Fin L → Matrix (Fin W) (Fin W) ℂ)
    (hV : ∀ b,(V b)ᴴ*V b=1) (hU : ∀ b,(U b)ᴴ*U b=1)
    (l r : Fin (OpenJointScalarCount W L+1) → ℂ) (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0)
    (v : JointSupportedEntry (openJointScalarSupport hW hL) → ℂ) :
    let S := openJointScalarSupport hW hL
    let hS := openJointScalarSupport_pivots hW hL
    let B := jointConstraintGraphMatrix S hS l r
    let T := openJointScalarRotation hW hL V U
    let A := openScalarBlockDiagonal hW hL V
    let Z := openScalarBlockDiagonal hW hL U
    (∃ y,(T*B)*ᵥy=v) ↔
      (l ᵥ*A) ᵥ*jointMatrixOfEntries S v=0 ∧ jointMatrixOfEntries S v*ᵥ(Zᴴ*ᵥr)=0 := by
  intro S hS B T A Z
  let R := jointConstraintActionRotation A Z
  let C := jointFullConstraintMatrix S l r
  let C' := jointFullConstraintMatrix S (l ᵥ*A) (Zᴴ*ᵥr)
  have hT : Tᴴ*T=1 := openJointScalarRotation_star_mul hW hL V U
    (fun b ↦ mul_eq_one_comm.mp (hV b)) hU
  have hEq : C'*T=R*C := jointFullConstraintMatrix_openJointScalarRotation hW hL V U hV
    (fun b ↦ mul_eq_one_comm.mp (hU b)) l r
  have hR : Rᴴ*R=1 := jointConstraintActionRotation_star_mul A Z
    (mul_eq_one_comm.mp (openScalarBlockDiagonal_star_mul hW hL V hV))
    (openScalarBlockDiagonal_star_mul hW hL U hU)
  have h0 (l' r' : Fin (OpenJointScalarCount W L+1) → ℂ) (x : JointSupportedEntry S → ℂ) :
      jointFullConstraintMatrix S l' r'*ᵥx=0 ↔
        l' ᵥ*jointMatrixOfEntries S x=0 ∧ jointMatrixOfEntries S x*ᵥr'=0 := by
    rw [jointFullConstraintMatrix_mulVec]
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · funext i
        exact congrFun h (.inr i)
      · funext i
        exact congrFun h (.inl i)
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂]
      funext i
      cases i <;> rfl
  have hKernel (x : JointSupportedEntry S → ℂ) :
      C'*ᵥ(T*ᵥx)=0 ↔ C*ᵥx=0 := by
    rw [Matrix.mulVec_mulVec,hEq,← Matrix.mulVec_mulVec]
    constructor
    · intro hx
      have h := congrArg (fun y ↦ Rᴴ*ᵥy) hx
      rwa [Matrix.mulVec_mulVec,hR,Matrix.one_mulVec,Matrix.mulVec_zero] at h
    · intro h
      rw [h,Matrix.mulVec_zero]
  rw [← h0]
  constructor
  · rintro ⟨y,rfl⟩
    rw [← Matrix.mulVec_mulVec,hKernel]
    apply (h0 l r (B*ᵥy)).mpr
    exact ((jointConstraintGraph_range S hS l r hl hr (B*ᵥy)).mp ⟨y,rfl⟩).symm
  · intro hv
    let x := Tᴴ*ᵥv
    have hx : T*ᵥx=v := by rw [show x=Tᴴ*ᵥv from rfl,Matrix.mulVec_mulVec,mul_eq_one_comm.mp hT,Matrix.one_mulVec]
    have hc : C*ᵥx=0 := (hKernel x).mp (hx ▸ hv)
    obtain ⟨y,hy⟩ := (jointConstraintGraph_range S hS l r hl hr x).mpr ((h0 l r x).mp hc).symm
    exact ⟨y,by rw [← Matrix.mulVec_mulVec,hy,hx]⟩

end NHBandPoisson
