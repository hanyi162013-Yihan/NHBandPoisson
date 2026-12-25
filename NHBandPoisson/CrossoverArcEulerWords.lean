module

public import NHBandPoisson.CrossoverArcEulerTransfer

/-! Choosing the nonidentity part of each Euler factor gives descending
words of sites, with an exact generating sum for their degrees. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def crossoverArcEulerIndexWords : ℕ→List (List ℕ)
  | 0 => [[]]
  | n+1 => crossoverArcEulerIndexWords n ++ (crossoverArcEulerIndexWords n).map (n::·)

theorem crossoverArcEulerIndexWords_descending {n : ℕ} {w : List ℕ}
    (hw : w∈crossoverArcEulerIndexWords n) : w.Pairwise (·>·) ∧ ∀ j∈w,j<n := by
  induction n generalizing w with
  | zero =>
    have h : w=[] := by simpa [crossoverArcEulerIndexWords] using hw
    subst w
    simp
  | succ n ih =>
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨hOrd,hBound⟩ := ih h
      exact ⟨hOrd,fun j hj ↦ Nat.lt_succ_of_lt (hBound j hj)⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨hOrd,hBound⟩ := ih hv
      refine ⟨List.pairwise_cons.mpr ⟨hBound,hOrd⟩,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hBound _ hj)

theorem crossoverArc_sum_map_mul_left {A α : Type*} [Semiring A] (a : A) (f : α→A) (xs : List α) :
    (xs.map (fun x ↦ a*f x)).sum=a*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem sum_crossoverArcEulerIndexWords_weight (x : ℝ) (n : ℕ) :
    ((crossoverArcEulerIndexWords n).map (fun w ↦ x^w.length)).sum=(1+x)^n := by
  induction n with
  | zero => simp [crossoverArcEulerIndexWords]
  | succ n ih =>
    rw [crossoverArcEulerIndexWords,List.map_append,List.sum_append,List.map_map]
    change _ + ((crossoverArcEulerIndexWords n).map (fun w ↦ x^(w.length+1))).sum=_
    simp_rw [pow_succ',crossoverArc_sum_map_mul_left,ih]
    ring

theorem crossoverArcEulerTransfer_eq_word_sum (r s δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) :
    let L (j : ℕ) : M := δ • (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p j,q j])
    crossoverArcEulerTransfer r s δ p q n =
      ((crossoverArcEulerIndexWords n).map (fun w ↦ (w.map L).prod)).sum := by
  intro L
  induction n with
  | zero => simp [crossoverArcEulerTransfer,crossoverArcEulerIndexWords]
  | succ n ih =>
    change (1+L n)*crossoverArcEulerTransfer r s δ p q n=_
    rw [add_mul,one_mul,ih,crossoverArcEulerIndexWords,List.map_append,List.sum_append,List.map_map]
    change _ + L n*((crossoverArcEulerIndexWords n).map (fun w ↦ (w.map L).prod)).sum =
      _ + ((crossoverArcEulerIndexWords n).map (fun w ↦ L n*(w.map L).prod)).sum
    rw [crossoverArc_sum_map_mul_left]

end NHBandPoisson
