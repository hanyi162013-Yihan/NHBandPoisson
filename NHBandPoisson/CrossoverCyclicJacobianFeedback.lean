module

public import NHBandPoisson.CrossoverCyclicFeedbackDeterminant
public import NHBandPoisson.GinibreCyclicJacobianBlocks
public import NHBandPoisson.GinibreJacobianLogDet

/-! The cyclic Jacobian is the product of its local diagonal block
determinants times a correction from one full circuit. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℝ

private theorem det_crossoverJacobianBlock_refl {n : ℕ} (A : Fin (n+1)→M) :
    (ginibreCyclicJacobianBlock (Equiv.refl _) A).det=∏ i,(A i).det := by
  let e := Equiv.prodComm I (Fin (n+1))
  have h : ginibreCyclicJacobianBlock (Equiv.refl _) A=Matrix.reindex e e (Matrix.blockDiagonal A) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hij : j=i <;> simp [ginibreCyclicJacobianBlock,e,Matrix.blockDiagonal_apply,hij,eq_comm]
  rw [h,Matrix.det_reindex_self,Matrix.det_blockDiagonal]

omit [DecidableEq I] in
private theorem diagonal_mul_crossoverJacobianBlock {n : ℕ}
    (A B : Fin (n+1)→M) (p : Fin (n+1)≃Fin (n+1)) :
    ginibreCyclicJacobianBlock (Equiv.refl _) A*ginibreCyclicJacobianBlock p B=
      ginibreCyclicJacobianBlock p (fun i ↦ A i*B i) := by
  classical
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  calc
    _ = ∑ c : I,ginibreCyclicJacobianBlock (Equiv.refl _) A (i,a) (i,c)*
        ginibreCyclicJacobianBlock p B (i,c) (j,b) := by
      apply Finset.sum_eq_single i
      · intro u _ hu
        simp [ginibreCyclicJacobianBlock,hu]
      · simp
    _ = _ := by
      by_cases hp : j=p i <;> simp [ginibreCyclicJacobianBlock,hp,Matrix.mul_apply]

theorem det_crossoverCyclicJacobianBlocks {n : ℕ} (A B : Fin (n+1)→M)
    (hA : ∀ i,IsUnit (A i).det) :
    let p := (finRotate (n+1)).symm
    let C (i : Fin (n+1)) := -((A i)⁻¹*B i)
    (ginibreCyclicJacobianBlock (Equiv.refl _) A+ginibreCyclicJacobianBlock p B).det=
      (∏ i,(A i).det)*(1-C 0*crossoverRecursionColumn C (Fin.last n)).det := by
  intro p C
  let U := ginibreCyclicJacobianBlock (Equiv.refl _) A
  have hStep : U*crossoverCyclicRecursion C = U+ginibreCyclicJacobianBlock p B := by
    change U*(1-ginibreCyclicJacobianBlock p C)=_
    rw [Matrix.mul_sub,Matrix.mul_one,diagonal_mul_crossoverJacobianBlock]
    have hBlock (i : Fin (n+1)) : A i*C i=-(B i) := by
      dsimp only [C]
      rw [Matrix.mul_neg,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (hA i),Matrix.one_mul]
    simp only [hBlock]
    have hNeg : ginibreCyclicJacobianBlock p (fun i ↦ -(B i)) = -ginibreCyclicJacobianBlock p B := by
      ext ⟨i,a⟩ ⟨j,b⟩
      by_cases h : j=p i <;> simp [ginibreCyclicJacobianBlock,h]
    rw [hNeg,sub_neg_eq_add]
  change (U+ginibreCyclicJacobianBlock p B).det=_
  rw [← hStep,Matrix.det_mul,det_crossoverJacobianBlock_refl,det_crossoverCyclicRecursion]

theorem norm_crossoverRecursionColumn_le [Nonempty I] {n : ℕ} (C : Fin (n+1)→M)
    {ρ : ℝ} (hρ : 0≤ρ) (hC : ∀ i,‖C i‖≤ρ) (i : Fin (n+1)) :
    ‖crossoverRecursionColumn C i‖≤ρ^i.val := by
  induction i using Fin.induction with
  | zero => rw [show crossoverRecursionColumn C 0=1 from rfl,Fin.val_zero,pow_zero,norm_one]
  | succ i ih =>
    rw [show crossoverRecursionColumn C i.succ=C i.succ*crossoverRecursionColumn C i.castSucc from rfl,
      Fin.val_succ,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hC i.succ) ih (norm_nonneg _) hρ)

theorem norm_crossoverCyclicFeedback_le [Nonempty I] {n : ℕ} (C : Fin (n+1)→M)
    {ρ : ℝ} (hρ : 0≤ρ) (hC : ∀ i,‖C i‖≤ρ) :
    ‖C 0*crossoverRecursionColumn C (Fin.last n)‖≤ρ^(n+1) := by
  rw [pow_succ']
  exact (norm_mul_le _ _).trans (mul_le_mul (hC 0)
    (norm_crossoverRecursionColumn_le C hρ hC (Fin.last n)) (norm_nonneg _) hρ)

end NHBandPoisson
