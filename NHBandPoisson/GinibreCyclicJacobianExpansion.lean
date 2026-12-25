module

public import NHBandPoisson.GinibreCyclicCoordinateJacobian
public import NHBandPoisson.GinibreAngularFilterOperator

/-! The exact leading, commutator, and residual matrices of the cyclic derivative. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Matrix.Norms.Operator

namespace NHBandPoisson

theorem ginibreCyclicJacobianBlock_add {J I : Type*} [DecidableEq J]
    (σ : J ≃ J) (A B : J → Matrix I I ℝ) :
    ginibreCyclicJacobianBlock σ (fun j ↦ A j+B j) =
      ginibreCyclicJacobianBlock σ A+ginibreCyclicJacobianBlock σ B := by
  ext i j
  by_cases h : j.1=σ i.1 <;> simp [ginibreCyclicJacobianBlock,h]

theorem ginibreCyclicJacobianBlock_const_smul_one {J I : Type*} [DecidableEq J] [DecidableEq I]
    (σ : J ≃ J) (β : ℝ) :
    ginibreCyclicJacobianBlock σ (fun _ ↦ β • (1:Matrix I I ℝ)) =
      (β • (show Equiv.Perm J from σ).permMatrix ℝ) ⊗ₖ (1:Matrix I I ℝ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [ginibreCyclicJacobianBlock,Matrix.of_apply,Matrix.kronecker_apply,Matrix.smul_apply,
    Matrix.one_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,
    Option.mem_some_iff,smul_eq_mul]
  have h : σ i=j ↔ j=σ i := eq_comm
  simp only [h,mul_ite,mul_zero,mul_one,ite_mul,zero_mul]
  by_cases h₁ : j=σ i <;> by_cases h₂ : a=b <;> simp only [h₁,h₂,ite_true,ite_false,mul_zero,mul_one,zero_mul]

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem ginibreCyclicJacobianBlock_leading (l : ℕ) (β₀ β₁ : ℝ) :
    ginibreCyclicJacobianBlock (Equiv.refl (Fin (l+1))) (fun _ ↦ β₁ • (1:Matrix I I ℝ))+
      ginibreCyclicJacobianBlock (finRotate (l+1)).symm (fun _ ↦ β₀ • (1:Matrix I I ℝ)) =
    (ginibreCyclicFilterMatrix (l+1) β₀ β₁) ⊗ₖ (1:Matrix I I ℝ) := by
  rw [ginibreCyclicJacobianBlock_const_smul_one,ginibreCyclicJacobianBlock_const_smul_one,
    Matrix.permMatrix_refl,← Matrix.add_kronecker,ginibreCyclicFilterMatrix_eq_permMatrix]

theorem ginibreCyclicCoordinateJacobianMatrix_eq_expansion (l : ℕ) (β₀ β₁ : ℝ)
    (x : Fin (l+1) × I → ℝ)
    (h : ∀ i, DifferentiableAt ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2)
       (β₀ • ginibreCyclicCoordinateMatrix x ((finRotate (l+1)).symm i),β₁ • ginibreCyclicCoordinateMatrix x i)) :
    let prev := (finRotate (l+1)).symm
    let ξ := ginibreCyclicCoordinateMatrix x
    let D₀ (i : Fin (l+1)) := ginibreAngularLocalRightCommutator β₀ β₁ (ξ (prev i))
    let D₁ (i : Fin (l+1)) := ginibreAngularLocalLeftCommutator β₀ β₁ (ξ i)
    let R₀ (i : Fin (l+1)) := ginibreAngularLocalRightRemainder β₀ β₁ (ξ (prev i)) (ξ i)
    let R₁ (i : Fin (l+1)) := ginibreAngularLocalLeftRemainder β₀ β₁ (ξ (prev i)) (ξ i)
    ginibreCyclicCoordinateJacobianMatrix prev β₀ β₁ x =
      ((ginibreCyclicFilterMatrix (l+1) β₀ β₁) ⊗ₖ (1:Matrix I I ℝ))+
      (ginibreCyclicJacobianBlock (Equiv.refl _) D₀+ginibreCyclicJacobianBlock prev D₁)+
      (ginibreCyclicJacobianBlock (Equiv.refl _) R₀+ginibreCyclicJacobianBlock prev R₁) := by
  let prev := (finRotate (l+1)).symm
  let ξ := ginibreCyclicCoordinateMatrix x
  let D₀ i := ginibreAngularLocalRightCommutator β₀ β₁ (ξ (prev i))
  let D₁ i := ginibreAngularLocalLeftCommutator β₀ β₁ (ξ i)
  let R₀ i := ginibreAngularLocalRightRemainder β₀ β₁ (ξ (prev i)) (ξ i)
  let R₁ i := ginibreAngularLocalLeftRemainder β₀ β₁ (ξ (prev i)) (ξ i)
  have hRight : (fun i ↦ ginibreAngularLocalRightBlock β₀ β₁ (ξ (prev i)) (ξ i)) =
      (fun i ↦ β₁ • (1:Matrix I I ℝ)+D₀ i+R₀ i) := by
    funext i
    dsimp [D₀,R₀,ginibreAngularLocalRightRemainder]
    abel
  have hLeft : (fun i ↦ ginibreAngularLocalLeftBlock β₀ β₁ (ξ (prev i)) (ξ i)) =
      (fun i ↦ β₀ • (1:Matrix I I ℝ)+D₁ i+R₁ i) := by
    funext i
    dsimp [D₁,R₁,ginibreAngularLocalLeftRemainder]
    abel
  dsimp only
  change ginibreCyclicCoordinateJacobianMatrix prev β₀ β₁ x =
    _+(ginibreCyclicJacobianBlock (Equiv.refl _) D₀+ginibreCyclicJacobianBlock prev D₁)+
      (ginibreCyclicJacobianBlock (Equiv.refl _) R₀+ginibreCyclicJacobianBlock prev R₁)
  rw [ginibreCyclicCoordinateJacobianMatrix_eq_blocks prev β₀ β₁ x h]
  change ginibreCyclicJacobianBlock (Equiv.refl _) (fun i ↦ ginibreAngularLocalRightBlock β₀ β₁ (ξ (prev i)) (ξ i))+
      ginibreCyclicJacobianBlock prev (fun i ↦ ginibreAngularLocalLeftBlock β₀ β₁ (ξ (prev i)) (ξ i)) = _
  rw [hRight,hLeft]
  simp only [ginibreCyclicJacobianBlock_add]
  rw [← ginibreCyclicJacobianBlock_leading l β₀ β₁]
  abel

end NHBandPoisson
