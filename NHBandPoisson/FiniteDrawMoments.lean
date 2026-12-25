module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic

/-! Elementary first and joint moments of finite independent draws. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {I R : Type*} [Fintype I] [CommSemiring R]

/-- Product weight for an ordered list of finite draws. -/
def drawProductWeight {d : ℕ} (p : I → R) (f : Fin d → I) : R :=
  ∏ i, p (f i)

theorem sum_drawProductWeight (d : ℕ) (p : I → R) (hp : ∑ j, p j = 1) :
    ∑ f : Fin d → I, drawProductWeight p f = 1 := by
  calc
    _ = ∏ _i : Fin d, ∑ j, p j := (Fintype.prod_sum (fun (_ : Fin d) j ↦ p j)).symm
    _ = _ := by simp only [hp, Finset.prod_const_one]

omit [Fintype I] in
private theorem drawProductWeight_insert {d : ℕ} (p : I → R) (i : Fin (d + 1))
    (v : I) (f : Fin d → I) :
    drawProductWeight p (Fin.insertNth (α := fun _ : Fin (d + 1) ↦ I) i v f) =
      p v * drawProductWeight p f := by
  unfold drawProductWeight
  rw [Fin.prod_univ_succAbove
    (fun j ↦ p (Fin.insertNth (α := fun _ : Fin (d + 1) ↦ I) i v f j)) i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- The marginal at one slot has the original weights. -/
theorem sum_drawProductWeight_one {d : ℕ} (p : I → R) (hp : ∑ j, p j = 1)
    (i : Fin d) (F : I → R) :
    (∑ f : Fin d → I, drawProductWeight p f * F (f i)) = ∑ j, p j * F j := by
  cases d with
  | zero => exact i.elim0
  | succ d =>
    let e := Fin.insertNthEquiv (fun _ : Fin (d + 1) ↦ I) i
    rw [← Equiv.sum_comp e (fun f ↦ drawProductWeight p f * F (f i)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    have h (f : Fin d → I) : drawProductWeight p (e (j, f)) * F (e (j, f) i) =
        (p j * F j) * drawProductWeight p f := by
      change drawProductWeight p (Fin.insertNth (α := fun _ : Fin (d + 1) ↦ I) i j f) *
        F (Fin.insertNth (α := fun _ : Fin (d + 1) ↦ I) i j f i) = _
      rw [drawProductWeight_insert, Fin.insertNth_apply_same]
      exact mul_right_comm _ _ _
    simp only [h, ← Finset.mul_sum, sum_drawProductWeight d p hp, mul_one]

/-- Distinct slots factor into a product of the two one-slot moments. -/
theorem sum_drawProductWeight_two {d : ℕ} (p : I → R) (hp : ∑ j, p j = 1)
    (i j : Fin d) (hij : i ≠ j) (F G : I → R) :
    (∑ f : Fin d → I, drawProductWeight p f * (F (f i) * G (f j))) =
      (∑ s, p s * F s) * ∑ s, p s * G s := by
  cases d with
  | zero => exact i.elim0
  | succ d =>
    let e := Fin.insertNthEquiv (fun _ : Fin (d + 1) ↦ I) i
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
    rw [← Equiv.sum_comp e (fun f ↦ drawProductWeight p f * (F (f i) * G (f j))),
      Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    have h (f : Fin d → I) : drawProductWeight p (e (s, f)) * (F (e (s, f) i) * G (e (s, f) j)) =
        (p s * F s) * (drawProductWeight p f * G (f j')) := by
      change drawProductWeight p (Fin.insertNth (α := fun _ : Fin (d + 1) ↦ I) i s f) *
        (F (Fin.insertNth (α := fun _ : Fin (d + 1) ↦ I) i s f i) *
          G (Fin.insertNth (α := fun _ : Fin (d + 1) ↦ I) i s f j)) = _
      rw [drawProductWeight_insert, Fin.insertNth_apply_same, ← hj', Fin.insertNth_apply_succAbove]
      ac_rfl
    simp only [h, ← Finset.mul_sum, sum_drawProductWeight_one p hp j' G]

end NHBandPoisson
