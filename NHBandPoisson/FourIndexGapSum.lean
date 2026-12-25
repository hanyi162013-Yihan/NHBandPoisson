module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A symmetric four-index sum with summable weights on the two
outer gaps has at most quadratic growth. -/

@[expose] public section

open Function
open scoped BigOperators

namespace NHBandPoisson

theorem sum_fourIndex_le_of_outerGaps {n : ℕ} {F : (Fin 4 → Fin n) → ℝ}
    {w : ℕ → ℝ} (hw : ∀ d, 0 ≤ w d)
    (hPerm : ∀ (x : Fin 4 → Fin n) (σ : Equiv.Perm (Fin 4)), F (x ∘ σ) = F x)
    (hBound : ∀ x : Fin 4 → Fin n, Monotone x →
      F x ≤ w ((x 1).val-(x 0).val)*w ((x 3).val-(x 2).val)) :
    (∑ x, F x) ≤ 24*(n:ℝ)^2*(∑ d : Fin n, w d.val)^2 := by
  classical
  let y (x : Fin 4 → Fin n) := x ∘ Tuple.sort x
  have hy x : Monotone (y x) := Tuple.monotone_sort x
  let l (x : Fin 4 → Fin n) : Fin n :=
    ⟨(y x 1).val-(y x 0).val,(Nat.sub_le _ _).trans_lt (y x 1).isLt⟩
  let r (x : Fin 4 → Fin n) : Fin n :=
    ⟨(y x 3).val-(y x 2).val,(Nat.sub_le _ _).trans_lt (y x 3).isLt⟩
  let e (x : Fin 4 → Fin n) : Equiv.Perm (Fin 4) × Fin n × Fin n × Fin n × Fin n :=
    (Tuple.sort x,y x 1,y x 2,l x,r x)
  have he : Injective e := by
    intro x z h
    have hσ : Tuple.sort x = Tuple.sort z := congrArg Prod.fst h
    have h₁ : y x 1 = y z 1 := congrArg (fun p ↦ p.2.1) h
    have h₂ : y x 2 = y z 2 := congrArg (fun p ↦ p.2.2.1) h
    have hL : (y x 1).val-(y x 0).val = (y z 1).val-(y z 0).val :=
      congrArg (fun p ↦ p.2.2.2.1.val) h
    have hR : (y x 3).val-(y x 2).val = (y z 3).val-(y z 2).val :=
      congrArg (fun p ↦ p.2.2.2.2.val) h
    have h₀ : y x 0 = y z 0 := by
      apply Fin.ext
      have hx : (y x 0).val ≤ (y x 1).val := hy x (by decide)
      have hz : (y z 0).val ≤ (y z 1).val := hy z (by decide)
      rw [h₁] at hx hL
      omega
    have h₃ : y x 3 = y z 3 := by
      apply Fin.ext
      have hx : (y x 2).val ≤ (y x 3).val := hy x (by decide)
      have hz : (y z 2).val ≤ (y z 3).val := hy z (by decide)
      rw [h₂] at hx hR
      omega
    have hY : y x = y z := by
      funext i
      fin_cases i
      exacts [h₀,h₁,h₂,h₃]
    have hE : x ∘ Tuple.sort x = z ∘ Tuple.sort x := by
      simpa only [y,← hσ] using hY
    exact (Tuple.sort x).surjective.injective_comp_right hE
  let G (p : Equiv.Perm (Fin 4) × Fin n × Fin n × Fin n × Fin n) :=
    w p.2.2.2.1.val*w p.2.2.2.2.val
  have hSum : (∑ x, F x) ≤ ∑ p, G p := by
    apply Finset.sum_le_sum_of_injOn e he.injOn (Finset.image_subset_iff.mpr fun _ _ ↦ Finset.mem_univ _)
    · intro x _
      rw [← hPerm x (Tuple.sort x)]
      exact hBound (y x) (hy x)
    · exact fun p _ _ ↦ mul_nonneg (hw _) (hw _)
  refine hSum.trans_eq ?_
  unfold G
  simp only [Fintype.sum_prod_type,← Finset.mul_sum]
  simp only [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Fintype.card_perm,nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

end NHBandPoisson
