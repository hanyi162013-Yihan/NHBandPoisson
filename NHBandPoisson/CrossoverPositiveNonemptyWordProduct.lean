module

public import NHBandPoisson.CrossoverPositiveDirectWordCoefficient

/-! The positive Gram perturbation has zero constant coefficient.
Its powers therefore need only interior splits of the word. -/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace NHBandPoisson

def crossoverNonemptyWordProduct (f g : List (Fin 6)→ℚ) (w : List (Fin 6)) : ℚ :=
  ((List.finRange (w.length+1)).map fun i ↦
    if 0 < i.val ∧ i.val < w.length then f (w.take i.val)*g (w.drop i.val) else 0).sum

theorem crossoverNonemptyWordProduct_eq (f g : List (Fin 6)→ℚ) (hf : f []=0) (hg : g []=0)
    (w : List (Fin 6)) : crossoverNonemptyWordProduct f g w=crossoverWordReadoutProduct f g w := by
  unfold crossoverNonemptyWordProduct crossoverWordReadoutProduct
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : 0 < i.val ∧ i.val < w.length
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]
    have hiLe : i.val≤w.length := Nat.le_of_lt_succ i.isLt
    have h : i.val=0 ∨ i.val=w.length := by omega
    rcases h with h | h
    · simp [h,hf]
    · simp [h,hg]

theorem crossoverNonemptyWordProduct_nil (f g : List (Fin 6)→ℚ) :
    crossoverNonemptyWordProduct f g []=0 := by
  simp [crossoverNonemptyWordProduct,List.finRange_succ]

theorem crossoverPositiveGramDirectWordReadout_nil : crossoverPositiveGramDirectWordReadout []=0 := by
  decide +kernel

theorem crossoverWordPolynomialReadout_nonempty_mul {P Q : Polynomial CrossoverPositiveWordAlgebra}
    {f g : List (Fin 6)→ℚ}
    (hP : CrossoverWordPolynomialReadout P f) (hQ : CrossoverWordPolynomialReadout Q g)
    (hf : f []=0) (hg : g []=0) :
    CrossoverWordPolynomialReadout (P*Q) (crossoverNonemptyWordProduct f g) := by
  intro j w
  rw [crossoverNonemptyWordProduct_eq f g hf hg]
  exact crossoverWordPolynomialReadout_mul hP hQ j w

def crossoverPositiveFastWordCoefficient (w : List (Fin 6)) : ℚ :=
  let G := crossoverPositiveGramDirectWordReadout
  let G₂ := crossoverNonemptyWordProduct G G
  let G₃ := crossoverNonemptyWordProduct G₂ G
  let G₄ := crossoverNonemptyWordProduct G₃ G
  G w+(-1/2)*G₂ w+(1/3)*G₃ w+(-1/4)*G₄ w

theorem crossoverPositiveFastWordCoefficient_eq (w : List (Fin 6)) :
    crossoverPositiveFastWordCoefficient w=crossoverPositiveDirectWordCoefficient w := by
  let G := crossoverPositiveGramDirectWordReadout
  have hG : G []=0 := crossoverPositiveGramDirectWordReadout_nil
  have hU (w : List (Fin 6)) :
      crossoverWordReadoutProduct crossoverUnitWordReadout G w=G w := by
    unfold crossoverWordReadoutProduct
    rw [← Fin.sum_univ_def]
    rw [Finset.sum_eq_single 0]
    · simp [crossoverUnitWordReadout]
    · intro i _ hi
      have h := i.isLt
      have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun hz ↦ hi (Fin.ext hz))
      have hNonempty : w.take i.val≠[] := by
        intro hw
        have hlen := congrArg List.length hw
        simp only [List.length_take,List.length_nil] at hlen
        omega
      simp [crossoverUnitWordReadout,hNonempty]
    · simp
  have he : crossoverWordReadoutProduct crossoverUnitWordReadout G=G := funext hU
  let G₂ := crossoverNonemptyWordProduct G G
  let G₃ := crossoverNonemptyWordProduct G₂ G
  have h₂ : G₂=crossoverWordReadoutProduct G G :=
    funext (crossoverNonemptyWordProduct_eq _ _ hG hG)
  have h₃ : G₃=crossoverWordReadoutProduct (crossoverWordReadoutProduct G G) G := by
    funext w
    exact (crossoverNonemptyWordProduct_eq _ _ (crossoverNonemptyWordProduct_nil _ _) hG w).trans
      (congrArg (fun g ↦ crossoverWordReadoutProduct g G w) h₂)
  have h₄ : crossoverNonemptyWordProduct G₃ G=
      crossoverWordReadoutProduct (crossoverWordReadoutProduct (crossoverWordReadoutProduct G G) G) G := by
    funext w
    exact (crossoverNonemptyWordProduct_eq _ _ (crossoverNonemptyWordProduct_nil _ _) hG w).trans
      (congrArg (fun g ↦ crossoverWordReadoutProduct g G w) h₃)
  let P := crossoverWordReadoutProduct
  let G₄ := crossoverNonemptyWordProduct G₃ G
  let H := P crossoverUnitWordReadout G
  let H₂ := P H G
  let H₃ := P H₂ G
  let H₄ := P H₃ G
  change G w+(-1/2)*G₂ w+(1/3)*G₃ w+(-1/4)*G₄ w=
    G w+(-1/2)*H₂ w+(1/3)*H₃ w+(-1/4)*H₄ w
  unfold H₄ H₃ H₂ H P
  rw [he,← h₄,← h₃,← h₂]

end NHBandPoisson
