module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Edge assignments on a path, with prescribed vertex multiplicities. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

private theorem sum_pathPrefix_eq {n : ℕ} (f : Fin n → Fin (n + 1))
    (hf : ∀ e, f e = e.castSucc ∨ f e = e.succ) (j : Fin n) :
    (∑ e, if (f e).val ≤ j.val then 1 else 0) =
      (∑ e : Fin n, if e < j then 1 else 0) + (if f j = j.castSucc then 1 else 0) := by
  let d (e : Fin n) : ℕ := if e = j ∧ f j = j.castSucc then 1 else 0
  have h (e : Fin n) :
      (if (f e).val ≤ j.val then 1 else 0) = (if e < j then 1 else 0) + d e := by
    rcases lt_trichotomy e j with h | rfl | h
    · have hval : e.val < j.val := h
      have hle : (f e).val ≤ j.val := by
        rcases hf e with hl | hr
        · rw [hl, Fin.val_castSucc]
          omega
        · rw [hr, Fin.val_succ]
          omega
      simp [hle, h, ne_of_lt h, d]
    · rcases hf e with hl | hr
      · simp [d, hl]
      · simp [d, hr, Fin.ext_iff]
    · have hval : j.val < e.val := h
      have hn : ¬ (f e).val ≤ j.val := by
        rcases hf e with hl | hr
        · rw [hl, Fin.val_castSucc]
          omega
        · rw [hr, Fin.val_succ]
          omega
      simp [d, hn, not_lt_of_gt h, ne_of_gt h]
  simp only [h, Finset.sum_add_distrib]
  congr 1
  by_cases hj : f j = j.castSucc <;> simp [d, hj]

private theorem sum_prefix_eq_of_vertexMultiplicity {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (f g : E → V) (p : V → Prop) [DecidablePred p]
    (h : ∀ v, (∑ e, if f e = v then 1 else 0 : ℕ) = ∑ e, if g e = v then 1 else 0) :
    (∑ e, if p (f e) then 1 else 0 : ℕ) = ∑ e, if p (g e) then 1 else 0 := by
  have hsum (a : E → V) :
      (∑ e, if p (a e) then 1 else 0 : ℕ) =
        ∑ v, (∑ e, if a e = v then 1 else 0) * (if p v then 1 else 0) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hsum f, hsum g]
  simp only [h]

/-- If each path edge is assigned to one of its endpoints, the vertex
multiplicities determine the assignment. -/
theorem pathAssignment_eq_of_vertexMultiplicity {n : ℕ} (f g : Fin n → Fin (n + 1))
    (hf : ∀ e, f e = e.castSucc ∨ f e = e.succ)
    (hg : ∀ e, g e = e.castSucc ∨ g e = e.succ)
    (h : ∀ v, (∑ e, if f e = v then 1 else 0 : ℕ) = ∑ e, if g e = v then 1 else 0) : f = g := by
  funext j
  have hp := sum_prefix_eq_of_vertexMultiplicity f g (fun v ↦ v.val ≤ j.val) h
  rw [sum_pathPrefix_eq f hf j, sum_pathPrefix_eq g hg j] at hp
  have hchoice := Nat.add_left_cancel hp
  rcases hf j with hl | hr <;> rcases hg j with hl' | hr' <;>
    simp_all [Fin.ext_iff]

/-- A deleted cycle bond leaves a path, so a compatible set of vertex
multiplicities still determines the assignments of the remaining edges. -/
theorem deletedCycleAssignment_eq_of_vertexMultiplicity {n : ℕ} (d : Fin (n + 1))
    (f g : Fin n → Fin (n + 1))
    (hf : ∀ e, f e = d.succAbove e ∨ f e = finRotate (n + 1) (d.succAbove e))
    (hg : ∀ e, g e = d.succAbove e ∨ g e = finRotate (n + 1) (d.succAbove e))
    (h : ∀ v, (∑ e, if f e = v then 1 else 0 : ℕ) = ∑ e, if g e = v then 1 else 0) : f = g := by
  let I := Fin (n + 1)
  let ρ : I ≃ I := Equiv.addRight (finRotate (n + 1) d)
  have hlast : ρ (Fin.last n) = d := by
    change Fin.last n + finRotate (n + 1) d = d
    rw [finRotate_apply, ← add_assoc, add_right_comm, ← finRotate_apply, finRotate_last, zero_add]
  let ρ' : {v : I // v ≠ Fin.last n} ≃ {v : I // v ≠ d} :=
    ρ.subtypeEquiv (fun v ↦ by simp only [← hlast, ne_eq, ρ.injective.eq_iff])
  let ε : Fin n ≃ Fin n :=
    (finSuccAboveEquiv (Fin.last n)).trans (ρ'.trans (finSuccAboveEquiv d).symm)
  have he (j : Fin n) : d.succAbove (ε j) = ρ j.castSucc := by
    have hz := (finSuccAboveEquiv d).apply_symm_apply (ρ' (finSuccAboveEquiv (Fin.last n) j))
    have hz' := congrArg Subtype.val hz
    simpa only [ε, ρ', Equiv.trans_apply, Equiv.subtypeEquiv_apply, finSuccAboveEquiv_apply,
      Fin.succAbove_last] using hz'
  have hrot (v : I) : finRotate (n + 1) (ρ v) = ρ (finRotate (n + 1) v) := by
    change finRotate (n + 1) (v + finRotate (n + 1) d) =
      finRotate (n + 1) v + finRotate (n + 1) d
    simp only [finRotate_apply]
    ac_rfl
  have hpath (j : Fin n) : finRotate (n + 1) j.castSucc = j.succ := by
    exact finRotate_of_lt j.isLt
  let F (a : Fin n → I) (j : Fin n) := ρ.symm (a (ε j))
  have hF (a : Fin n → I)
      (ha : ∀ e, a e = d.succAbove e ∨ a e = finRotate (n + 1) (d.succAbove e)) (j : Fin n) :
      F a j = j.castSucc ∨ F a j = j.succ := by
    rcases ha (ε j) with hl | hr
    · left
      simp [F, hl, he]
    · right
      simp [F, hr, he, hrot, hpath]
  have hsum (a : Fin n → I) (v : I) :
      (∑ e, if F a e = v then 1 else 0 : ℕ) = ∑ e, if a e = ρ v then 1 else 0 := by
    rw [← Equiv.sum_comp ε (fun e ↦ if a e = ρ v then (1 : ℕ) else 0)]
    apply Finset.sum_congr rfl
    intro e _
    have hv : F a e = v ↔ a (ε e) = ρ v := ρ.symm_apply_eq
    simp only [hv]
  have hf' : F f = F g :=
    pathAssignment_eq_of_vertexMultiplicity _ _ (hF f hf) (hF g hg) fun v ↦ by
      rw [hsum, hsum, h]
  funext e
  have heq := congrFun hf' (ε.symm e)
  exact ρ.symm.injective (by simpa [F] using heq)

end NHBandPoisson
