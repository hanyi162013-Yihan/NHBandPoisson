module

public import NHBandPoisson.CrossoverArcOrderedAlternatingProduct
public import NHBandPoisson.CrossoverArcBalancedBridgeWord

/-! The even alternating sample product is a product over disjoint
neighboring pairs in chronological order. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

def crossoverArcOrderedPairLeft (n : ℕ) (i : Fin n) : Fin (2*n) :=
  ⟨2*i.val,by omega⟩

def crossoverArcOrderedPairRight (n : ℕ) (i : Fin n) : Fin (2*n) :=
  ⟨2*i.val+1,by omega⟩

theorem crossoverArcOrderedPairLeft_le_right (n : ℕ) (i : Fin n) :
    crossoverArcOrderedPairLeft n i≤crossoverArcOrderedPairRight n i := by
  show 2*i.val≤2*i.val+1
  omega

theorem crossoverArcOrderedPairRight_le_left (n : ℕ) {i j : Fin n} (hij : i<j) :
    crossoverArcOrderedPairRight n i≤crossoverArcOrderedPairLeft n j := by
  change i.val<j.val at hij
  show 2*i.val+1≤2*j.val
  omega

theorem crossoverArcAlternatingSampleProduct_even_eq_pairs (n : ℕ) (a b : ℝ→ℂ)
    (t : Fin (2*n)→ℝ) :
    crossoverArcAlternatingSampleProduct (2*n) a b t =
      ∏ i, a (t (crossoverArcOrderedPairRight n i))*b (t (crossoverArcOrderedPairLeft n i)) := by
  induction n with
  | zero => simp [crossoverArcAlternatingSampleProduct]
  | succ n ih =>
    let L := crossoverArcOrderedPairLeft
    let R := crossoverArcOrderedPairRight
    change a (t (Fin.last (2*n+1)))*
      (b (t (Fin.last (2*n)).castSucc)*
        crossoverArcAlternatingSampleProduct (2*n) a b (fun i ↦ t i.castSucc.castSucc)) =
      ∏ i : Fin (n+1), a (t (R (n+1) i))*b (t (L (n+1) i))
    have hL (i : Fin n) : (L n i).castSucc.castSucc=L (n+1) i.castSucc := Fin.ext rfl
    have hR (i : Fin n) : (R n i).castSucc.castSucc=R (n+1) i.castSucc := Fin.ext rfl
    have hLastL : (Fin.last (2*n)).castSucc=L (n+1) (Fin.last n) := Fin.ext rfl
    have hLastR : Fin.last (2*n+1)=R (n+1) (Fin.last n) := Fin.ext rfl
    rw [ih,Fin.prod_univ_castSucc]
    dsimp only [L,R] at hL hR hLastL hLastR ⊢
    simp only [hL,hR,hLastL,hLastR]
    ring

theorem crossoverArcAlternatingSampleProduct_even_eq_marked_exponential (n : ℕ)
    (f g ψ : ℝ→ℂ) (t : Fin (2*n)→ℝ) :
    crossoverArcAlternatingSampleProduct (2*n)
      (fun x ↦ f x*Complex.exp (ψ x)) (fun x ↦ g x*Complex.exp (-ψ x)) t =
      (∏ i, f (t (crossoverArcOrderedPairRight n i))*g (t (crossoverArcOrderedPairLeft n i)))*
      Complex.exp (∑ i, (ψ (t (crossoverArcOrderedPairRight n i))-
          ψ (t (crossoverArcOrderedPairLeft n i)))) := by
  rw [crossoverArcAlternatingSampleProduct_even_eq_pairs,Complex.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_eq_add_neg,Complex.exp_add]
  ring

def crossoverArcOrderedPairStart {n : ℕ} (t : Fin (2*n)→ℝ)
    (ht : t∈crossoverArcOrderedTimeSimplex (2*n) 0 1) (i : Fin n) : unitInterval :=
  ⟨t (crossoverArcOrderedPairLeft n i),ht.2 _⟩

def crossoverArcOrderedPairEnd {n : ℕ} (t : Fin (2*n)→ℝ)
    (ht : t∈crossoverArcOrderedTimeSimplex (2*n) 0 1) (i : Fin n) : unitInterval :=
  ⟨t (crossoverArcOrderedPairRight n i),ht.2 _⟩

theorem crossoverArcOrderedPairStart_le_end {n : ℕ} (t : Fin (2*n)→ℝ)
    (ht : t∈crossoverArcOrderedTimeSimplex (2*n) 0 1) (i : Fin n) :
    (crossoverArcOrderedPairStart t ht i:ℝ)≤crossoverArcOrderedPairEnd t ht i :=
  ht.1 (crossoverArcOrderedPairLeft_le_right n i)

theorem crossoverArcOrderedPairEnd_le_start_of_lt {n : ℕ} (t : Fin (2*n)→ℝ)
    (ht : t∈crossoverArcOrderedTimeSimplex (2*n) 0 1) {i j : Fin n} (hij : i<j) :
    (crossoverArcOrderedPairEnd t ht i:ℝ)≤crossoverArcOrderedPairStart t ht j :=
  ht.1 (crossoverArcOrderedPairRight_le_left n hij)

theorem crossoverArcOrderedPair_separated {n : ℕ} (t : Fin (2*n)→ℝ)
    (ht : t∈crossoverArcOrderedTimeSimplex (2*n) 0 1) (i j : Fin n) (h : i≠j) :
    (crossoverArcOrderedPairEnd t ht i:ℝ)≤crossoverArcOrderedPairStart t ht j ∨
      (crossoverArcOrderedPairEnd t ht j:ℝ)≤crossoverArcOrderedPairStart t ht i :=
  (lt_or_gt_of_ne h).imp (crossoverArcOrderedPairEnd_le_start_of_lt t ht)
    (crossoverArcOrderedPairEnd_le_start_of_lt t ht)

end NHBandPoisson
