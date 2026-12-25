module

public import NHBandPoisson.KernelTransferBoundary
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-! Ordered matrix multiplication sums the weights of all path orientations. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The sum of the endpoint and edge weights of all finite paths is the
contraction of the ordered transfer product with the endpoint vectors. -/
theorem sum_pathWeight_eq_transfer (m : ℕ) (a b : I → ℝ) (T : Fin m → Matrix I I ℝ) :
    ∑ σ : Fin (m+1) → I, a (σ 0) *
      (∏ j : Fin m, T j (σ j.castSucc) (σ j.succ)) * b (σ (Fin.last m)) =
      (a ᵥ* (List.ofFn T).prod) ⬝ᵥ b := by
  induction m generalizing a with
  | zero =>
    let e := Fin.consEquiv (fun _ : Fin 1 ↦ I)
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp [e, Fin.consEquiv, dotProduct]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+2) ↦ I)
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ,
      Fin.castSucc_zero, ← Fin.succ_last, ← Fin.succ_castSucc]
    rw [List.ofFn_succ, List.prod_cons, ← Matrix.vecMul_vecMul, ← ih]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.vecMul_apply_eq_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

end NHBandPoisson
