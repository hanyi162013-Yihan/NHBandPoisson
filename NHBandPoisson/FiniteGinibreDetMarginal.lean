module

public import NHBandPoisson.FiniteGinibreKernel
public import Mathlib.GroupTheory.Perm.Fin

/-! Integrating one point of a finite Ginibre kernel determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

def finiteGinibreDet (N : ℕ) {k : ℕ} (x : Fin k → ℂ) : ℂ :=
  (Matrix.of (fun i j ↦ finiteGinibreKernel N (x i) (x j))).det

private def finiteGinibrePermTerm (N : ℕ) {k : ℕ} (x : Fin k → ℂ)
    (p : Equiv.Perm (Fin k)) : ℂ :=
  ((p.sign : ℤ) : ℂ) * ∏ i : Fin k, finiteGinibreKernel N (x (p i)) (x i)

private theorem finiteGinibreDet_eq_permSum (N : ℕ) {k : ℕ} (x : Fin k → ℂ) :
    finiteGinibreDet N x = ∑ p : Equiv.Perm (Fin k), finiteGinibrePermTerm N x p := by
  rw [finiteGinibreDet,Matrix.det_apply']
  rfl

private theorem finiteGinibrePermTerm_zero (N : ℕ) {k : ℕ} (x : Fin k → ℂ)
    (p : Equiv.Perm (Fin k)) (z : ℂ) :
    finiteGinibrePermTerm N (Fin.cons z x) (Equiv.Perm.decomposeFin.symm (0,p)) =
      finiteGinibrePermTerm N x p * finiteGinibreKernel N z z := by
  unfold finiteGinibrePermTerm
  rw [Fin.prod_univ_succ,Equiv.Perm.decomposeFin.symm_sign]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ,Fin.cons_zero,Fin.cons_succ]
  ac_rfl

private def finiteGinibrePermErased (N : ℕ) {k : ℕ} (x : Fin k → ℂ)
    (p : Equiv.Perm (Fin k)) (r : Fin k) : ℂ :=
  ((p.sign : ℤ) : ℂ) *
    ∏ i ∈ Finset.univ.erase r, finiteGinibreKernel N (x (p i)) (x i)

private theorem finiteGinibrePermTerm_succ (N : ℕ) {k : ℕ} (x : Fin k → ℂ)
    (p : Equiv.Perm (Fin k)) (s : Fin k) (z : ℂ) :
    let r := p.symm s
    finiteGinibrePermTerm N (Fin.cons z x) (Equiv.Perm.decomposeFin.symm (s.succ,p)) =
      -finiteGinibrePermErased N x p r *
        (finiteGinibreKernel N (x s) z * finiteGinibreKernel N z (x r)) := by
  intro r
  let f (i : Fin k) := finiteGinibreKernel N
    ((Fin.cons z x : Fin (k+1) → ℂ) (Equiv.swap 0 s.succ (p i).succ)) (x i)
  have hP : ∏ i ∈ Finset.univ.erase r, f i =
      ∏ i ∈ Finset.univ.erase r, finiteGinibreKernel N (x (p i)) (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hp : p i ≠ s := fun h ↦ (Finset.mem_erase.mp hi).1
      (p.injective (h.trans (p.apply_symm_apply s).symm))
    unfold f
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h ↦ hp (Fin.succ_injective _ h)),Fin.cons_succ]
  have hF : f r = finiteGinibreKernel N z (x r) := by
    unfold f
    rw [show p r = s from p.apply_symm_apply _,Equiv.swap_apply_right,Fin.cons_zero]
  unfold finiteGinibrePermTerm finiteGinibrePermErased
  rw [Fin.prod_univ_succ,Equiv.Perm.decomposeFin.symm_sign]
  simp only [ite_eq_right (Fin.succ_ne_zero s),Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ,Fin.cons_zero,Fin.cons_succ,Units.val_neg,Int.cast_neg,neg_one_mul]
  change -((p.sign : ℤ) : ℂ) * (finiteGinibreKernel N (x s) z * ∏ i : Fin k, f i) = _
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ r),hP,hF]
  ring

theorem integrable_finiteGinibreDet_cons (N : ℕ) {k : ℕ} (x : Fin k → ℂ) :
    Integrable (fun z ↦ finiteGinibreDet N (Fin.cons z x)) := by
  simp_rw [finiteGinibreDet_eq_permSum]
  apply integrable_finsetSum
  intro p _
  obtain ⟨⟨i,q⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective p
  refine Fin.cases ?_ (fun s ↦ ?_) i
  · simp_rw [finiteGinibrePermTerm_zero]
    exact (integrable_finiteGinibreKernel_diag N).const_mul _
  · simp_rw [finiteGinibrePermTerm_succ]
    exact (integrable_finiteGinibreKernel_mul N (x s) (x (q.symm s))).const_mul _

set_option maxHeartbeats 1800000 in
theorem integral_finiteGinibreDet_cons (N : ℕ) {k : ℕ} (x : Fin k → ℂ) :
    (∫ z, finiteGinibreDet N (Fin.cons z x)) = ((N : ℂ) - (k : ℂ)) * finiteGinibreDet N x := by
  have hTerm (p : Equiv.Perm (Fin (k+1))) :
      Integrable (fun z ↦ finiteGinibrePermTerm N (Fin.cons z x) p) := by
    obtain ⟨⟨i,q⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective p
    refine Fin.cases ?_ (fun s ↦ ?_) i
    · simp_rw [finiteGinibrePermTerm_zero]
      exact (integrable_finiteGinibreKernel_diag N).const_mul _
    · simp_rw [finiteGinibrePermTerm_succ]
      exact (integrable_finiteGinibreKernel_mul N (x s) (x (q.symm s))).const_mul _
  simp_rw [finiteGinibreDet_eq_permSum]
  rw [integral_finsetSum _ (fun p _ ↦ hTerm p)]
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp
    (fun p ↦ ∫ z, finiteGinibrePermTerm N (Fin.cons z x) p),Fintype.sum_prod_type,Fin.sum_univ_succ]
  have h₀ (q : Equiv.Perm (Fin k)) :
      (∫ z, finiteGinibrePermTerm N (Fin.cons z x) (Equiv.Perm.decomposeFin.symm (0,q))) =
        (N : ℂ) * finiteGinibrePermTerm N x q := by
    simp_rw [finiteGinibrePermTerm_zero]
    rw [integral_const_mul,integral_finiteGinibreKernel_diag,mul_comm]
  have hS (s : Fin k) (q : Equiv.Perm (Fin k)) :
      (∫ z, finiteGinibrePermTerm N (Fin.cons z x) (Equiv.Perm.decomposeFin.symm (s.succ,q))) =
        -finiteGinibrePermTerm N x q := by
    simp_rw [finiteGinibrePermTerm_succ]
    rw [integral_const_mul,integral_finiteGinibreKernel_mul]
    unfold finiteGinibrePermErased finiteGinibrePermTerm
    let r := q.symm s
    have hr : q r = s := q.apply_symm_apply s
    change -(((q.sign : ℤ) : ℂ) * ∏ i ∈ Finset.univ.erase r, finiteGinibreKernel N (x (q i)) (x i)) *
      finiteGinibreKernel N (x s) (x r) = _
    rw [← hr,neg_mul,neg_inj,mul_assoc]
    rw [Finset.prod_erase_mul Finset.univ (fun i : Fin k ↦ finiteGinibreKernel N (x (q i)) (x i))
      (Finset.mem_univ r)]
  simp_rw [h₀,hS,← Finset.mul_sum,Finset.sum_neg_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end NHBandPoisson
