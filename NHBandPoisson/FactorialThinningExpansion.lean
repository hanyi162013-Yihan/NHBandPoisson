module

public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic

/-! A finite thinning expansion with the sharp binomial remainder bound.
This is the deterministic estimate used in Lemma 12.4 of arXiv:2612.04018. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

/-- Iterated differences from inserting a list of marked points into a configuration. -/
def configurationDifference {X : Type*} (f : List X → ℝ) : List X → List X → ℝ
  | [], t => f t
  | a :: s, t => configurationDifference (fun u ↦ f (a :: u) - f u) s t

/-- The coefficient of degree `j` in the retention expansion at zero. -/
def thinningCoefficient {X : Type*} (f : List X → ℝ) (j : ℕ) (l : List X) : ℝ :=
  ((l.sublistsLen j).map (fun s ↦ configurationDifference f s [])).sum

/-- The expansion through degree `m - 1`. -/
def thinningTruncation {X : Type*} (f : List X → ℝ) (m : ℕ) (l : List X) : ℝ :=
  ∑ j ∈ Finset.range m, thinningCoefficient f j l

@[simp] theorem thinningCoefficient_zero {X : Type*} (f : List X → ℝ) (l : List X) :
    thinningCoefficient f 0 l = f [] := by
  simp [thinningCoefficient,configurationDifference]

theorem thinningCoefficient_succ_cons {X : Type*} (f : List X → ℝ) (j : ℕ) (a : X) (l : List X) :
    thinningCoefficient f (j+1) (a :: l) =
      thinningCoefficient f (j+1) l + thinningCoefficient (fun u ↦ f (a :: u) - f u) j l := by
  simp [thinningCoefficient,configurationDifference,List.map_map,Function.comp_def]

theorem thinningTruncation_succ_cons {X : Type*} (f : List X → ℝ) (m : ℕ) (a : X) (l : List X) :
    thinningTruncation f (m+1) (a :: l) =
      thinningTruncation f (m+1) l + thinningTruncation (fun u ↦ f (a :: u) - f u) m l := by
  simp only [thinningTruncation,Finset.sum_range_succ',thinningCoefficient_zero,
    thinningCoefficient_succ_cons,Finset.sum_add_distrib]
  ring

theorem abs_configurationDifference_le {X : Type*} {f : List X → ℝ} {C : ℝ}
    (h : ∀ t, |f t| ≤ C) (s t : List X) :
    |configurationDifference f s t| ≤ 2^s.length * C := by
  induction s generalizing f C with
  | nil => simpa [configurationDifference] using h t
  | cons a s ih =>
    have hStep (u : List X) : |f (a :: u) - f u| ≤ 2*C :=
      (abs_sub _ _).trans (by linarith [h (a :: u),h u])
    change |configurationDifference (fun u ↦ f (a :: u) - f u) s t| ≤ 2^(s.length+1)*C
    exact (ih hStep).trans_eq (by rw [pow_succ]; ring)

theorem abs_configurationDifference_le_of_unitInterval {X : Type*} {f : List X → ℝ}
    (h : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (s t : List X) (hs : s ≠ []) :
    |configurationDifference f s t| ≤ 2^(s.length-1) := by
  cases s with
  | nil => exact (hs rfl).elim
  | cons a s =>
    have hStep (u : List X) : |f (a :: u) - f u| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(h (a :: u)).1,(h (a :: u)).2,(h u).1,(h u).2]
    simpa [configurationDifference] using
      abs_configurationDifference_le hStep s t

/-- The remainder is controlled by the order-`m` differences, with one
contribution for each `m`-element subconfiguration. -/
theorem abs_thinningTruncation_error_le {X : Type*} (f : List X → ℝ) (m : ℕ) (l : List X)
    (C : ℝ) (h : ∀ s : List X, s.length = m → ∀ t : List X, |configurationDifference f s t| ≤ C) :
    |f l - thinningTruncation f m l| ≤ C * (l.length.choose m : ℝ) := by
  induction l generalizing f m with
  | nil =>
    cases m with
    | zero => simpa [thinningTruncation,configurationDifference] using h [] rfl []
    | succ m =>
      simp [thinningTruncation,Finset.sum_range_succ',thinningCoefficient,configurationDifference]
  | cons a l ih =>
    cases m with
    | zero => simpa [thinningTruncation,configurationDifference] using h [] rfl (a :: l)
    | succ m =>
      let g (u : List X) := f (a :: u) - f u
      have hG (s : List X) (hs : s.length = m) (t : List X) :
          |configurationDifference g s t| ≤ C :=
        h (a :: s) (by simpa using congrArg Nat.succ hs) t
      have hEq : f (a :: l) - thinningTruncation f (m+1) (a :: l) =
          (f l - thinningTruncation f (m+1) l) + (g l - thinningTruncation g m l) := by
        rw [thinningTruncation_succ_cons]
        dsimp [g]
        ring
      rw [hEq,List.length_cons,Nat.choose_succ_succ,Nat.cast_add,mul_add]
      calc
        _ ≤ C * (l.length.choose (m+1) : ℝ) + C * (l.length.choose m : ℝ) :=
          (abs_add_le _ _).trans (add_le_add (ih f (m+1) h) (ih g m hG))
        _ = _ := add_comm _ _

theorem abs_thinningTruncation_error_le_of_unitInterval {X : Type*} {f : List X → ℝ}
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (m : ℕ) (hm : 0 < m) (l : List X) :
    |f l - thinningTruncation f m l| ≤ 2^(m-1) * (l.length.choose m : ℝ) := by
  apply abs_thinningTruncation_error_le
  intro s hs t
  have hNot : s ≠ [] := by
    rintro rfl
    simp at hs
    omega
  simpa only [hs] using abs_configurationDifference_le_of_unitInterval hf s t hNot

end NHBandPoisson
