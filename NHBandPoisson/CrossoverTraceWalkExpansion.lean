module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Expanding a product of matrices entrywise joins adjacent indices.
Taking the trace closes this chain into a walk. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R]

omit [DecidableEq I] in
theorem sum_finSucc_functions {S : Type*} [AddCommMonoid S] {n : ℕ}
    (f : (Fin (n+1)→I)→S) : (∑ v,f v)=∑ a : I,∑ v : Fin n→I,f (Fin.cons a v) := by
  let e : (Fin (n+1)→I) ≃ I×(Fin n→I) :=
    { toFun := fun v ↦ (v 0,Fin.tail v)
      invFun := fun x ↦ Fin.cons x.1 x.2
      left_inv := fun v ↦ Fin.cons_self_tail v
      right_inv := fun x ↦ by simp }
  calc
    _ = ∑ x : I×(Fin n→I),f (e.symm x) := by
      apply Fintype.sum_equiv e
      intro v
      rw [e.symm_apply_apply]
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

set_option maxHeartbeats 4500000 in
theorem matrix_list_ofFn_prod_apply_eq_chain_sum
    (n : ℕ) (A : Fin (n+1)→Matrix I I R) (a b : I) :
    ((List.ofFn A).prod) a b=
      ∑ u : Fin n→I,∏ i : Fin (n+1),
        let v : Fin (n+2)→I := Fin.snoc (Fin.cons a u) b
        A i (v i.castSucc) (v i.succ) := by
  induction n generalizing a b with
  | zero =>
    have h (u : Fin 0→I) : (Fin.snoc (Fin.cons a u) b : Fin 2→I) 1=b := Fin.snoc_last _ _
    simp [List.ofFn_succ,List.ofFn_zero,h]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,Matrix.mul_apply,sum_finSucc_functions]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ih,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    rw [← Fin.cons_snoc_eq_snoc_cons a (Fin.cons c u) b]
    simp only [Fin.castSucc_zero,← Fin.succ_castSucc,Fin.cons_zero,Fin.cons_succ,Fin.snoc_apply_zero]

set_option maxHeartbeats 4500000 in
theorem trace_matrix_list_ofFn_prod_eq_walk_sum
    (n : ℕ) (A : Fin (n+1)→Matrix I I R) :
    ((List.ofFn A).prod).trace=
      ∑ v : Fin (n+1)→I,∏ i : Fin (n+1),A i (v i) (v (i+1)) := by
  unfold Matrix.trace Matrix.diag
  simp_rw [matrix_list_ofFn_prod_apply_eq_chain_sum,Fin.snoc_castSucc]
  rw [sum_finSucc_functions]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h (v : Fin (n+1)→I) :
      (Fin.snoc v (v 0) : Fin (n+2)→I) i.succ=v (i+1) := by
    by_cases hi : i=Fin.last n
    · subst i
      simp [Fin.last_add_one]
    · have hi' : i.val<n := by
        have hlt := i.isLt
        by_contra! h
        exact hi (Fin.ext (show i.val=n by omega))
      have he : i.succ=(i+1).castSucc := by
        apply Fin.ext
        simp only [Fin.val_succ,Fin.val_castSucc]
        exact (Fin.val_add_one_of_lt hi').symm
      rw [he,Fin.snoc_castSucc]
  let v : Fin (n+1)→I := Fin.cons a u
  exact congrArg (A i (v i)) (h v)

end NHBandPoisson
