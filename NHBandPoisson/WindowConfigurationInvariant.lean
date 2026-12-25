module

public import NHBandPoisson.WindowConfigurationEnumeration
public import Mathlib.Data.Nat.Choose.Sum

/-! Symmetric subconfiguration tests depend only on the counting measure. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace NHBandPoisson

private def sublistScore (a : List ℂ → ℝ) (k : ℕ) (l : List ℂ) : ℝ :=
  ((l.sublistsLen k).map a).sum

private theorem sublistScore_succ_cons (a : List ℂ → ℝ) (k : ℕ) (x : ℂ) (l : List ℂ) :
    sublistScore a (k+1) (x::l) =
      sublistScore a (k+1) l + sublistScore (a ∘ List.cons x) k l := by
  simp [sublistScore,List.sublistsLen_succ_cons,List.map_map]

private theorem sublistScore_perm {l t : List ℂ} (h : l.Perm t)
    (a : List ℂ → ℝ) (ha : ∀ l t, l.Perm t → a l = a t) (k : ℕ) :
    sublistScore a k l = sublistScore a k t := by
  induction h generalizing k a with
  | nil => rfl
  | cons x h ih =>
    cases k with
    | zero => simp [sublistScore]
    | succ k =>
      rw [sublistScore_succ_cons,sublistScore_succ_cons,ih a ha (k+1)]
      exact congrArg (_ + ·) (ih (a ∘ List.cons x) (fun l t hp ↦ ha _ _ (hp.cons x)) k)
  | swap x y l =>
    cases k with
    | zero => simp [sublistScore]
    | succ k =>
      cases k with
      | zero =>
        simp only [sublistScore_succ_cons]
        simp [sublistScore,add_assoc,add_left_comm]
        ring
      | succ k =>
        simp only [sublistScore_succ_cons]
        have he : (a ∘ List.cons y) ∘ List.cons x = (a ∘ List.cons x) ∘ List.cons y := by
          funext u
          exact ha _ _ (List.Perm.swap x y u)
        rw [he]
        ring
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ a ha k).trans (ih₂ a ha k)

theorem windowSubconfigurationSum_eq_of_configuration_eq {p q : WindowConfigurationState}
    (h : FinitePlanarPoisson.configuration p = FinitePlanarPoisson.configuration q)
    (a : List ℂ → ℝ) (ha : ∀ l t, l.Perm t → a l = a t) (k : ℕ) :
    windowSubconfigurationSum a k p = windowSubconfigurationSum a k q :=
  sublistScore_perm (windowStatePoints_perm_of_configuration_eq h) a ha k

private theorem abs_sum_map_le_mul_length {α : Type*} (a : α → ℝ) (l : List α) (C : ℝ)
    (h : ∀ x ∈ l, |a x| ≤ C) : |(l.map a).sum| ≤ C*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    have hx := h x List.mem_cons_self
    have hl := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    exact (abs_add_le _ _).trans (by linarith only [hx,hl])

theorem abs_windowSubconfigurationSum_le_choose (a : List ℂ → ℝ) (k : ℕ) (C : ℝ)
    (h : ∀ l, l.length = k → |a l| ≤ C) (p : WindowConfigurationState) :
    |windowSubconfigurationSum a k p| ≤ C*(p.1.choose k : ℝ) := by
  have hL := abs_sum_map_le_mul_length a ((windowStatePoints p).sublistsLen k) C
    (fun l hl ↦ h l (List.length_of_sublistsLen hl))
  simpa only [windowSubconfigurationSum,List.length_sublistsLen,windowStatePoints,List.length_ofFn]
    using hL

theorem abs_windowSubconfigurationSum_le_two_pow (a : List ℂ → ℝ) (k : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ l, l.length = k → |a l| ≤ C) (p : WindowConfigurationState) :
    |windowSubconfigurationSum a k p| ≤ C*(2:ℝ)^p.1 := by
  apply (abs_windowSubconfigurationSum_le_choose a k C h p).trans
  apply mul_le_mul_of_nonneg_left _ hC
  have hh : p.1.choose k ≤ 2^p.1 := by
    by_cases hk : k ≤ p.1
    · rw [← Nat.sum_range_choose]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
      exact Nat.zero_le _
  exact_mod_cast hh

end NHBandPoisson
