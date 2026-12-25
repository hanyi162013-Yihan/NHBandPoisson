module

public import NHBandPoisson.CrossoverFreeWordCoefficient

/-! Graded word coefficients can be evaluated recursively by cutting
the target word at each position. Its degree follows from its length. -/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace NHBandPoisson

def CrossoverWordPolynomialReadout (P : Polynomial CrossoverPositiveWordAlgebra)
    (f : List (Fin 6)→ℚ) : Prop :=
  ∀ j w,(P.coeff j).coeff (FreeMonoid.ofList w)=if j=w.length then f w else 0

def crossoverWordReadoutProduct (f g : List (Fin 6)→ℚ) (w : List (Fin 6)) : ℚ :=
  ((List.finRange (w.length+1)).map fun i ↦ f (w.take i.val)*g (w.drop i.val)).sum

theorem crossoverWordPolynomialReadout_mul {P Q : Polynomial CrossoverPositiveWordAlgebra}
    {f g : List (Fin 6)→ℚ} (hP : CrossoverWordPolynomialReadout P f) (hQ : CrossoverWordPolynomialReadout Q g) :
    CrossoverWordPolynomialReadout (P*Q) (crossoverWordReadoutProduct f g) := by
  intro j w
  unfold CrossoverWordPolynomialReadout at hP hQ
  rw [Polynomial.coeff_mul,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  simp only [coeff_mul_crossoverFreeWord]
  rw [Finset.sum_comm]
  have hOne (i : Fin (w.length+1)) :
      (∑ p ∈ Finset.antidiagonal j,
        (P.coeff p.1).coeff (FreeMonoid.ofList (w.take i.val))*
          (Q.coeff p.2).coeff (FreeMonoid.ofList (w.drop i.val)))=
        if j=w.length then f (w.take i.val)*g (w.drop i.val) else 0 := by
    have hLen := Nat.le_of_lt_succ i.isLt
    simp only [hP,hQ,List.length_take,List.length_drop,min_eq_left hLen]
    by_cases hj : j=w.length
    · rw [ite_eq_left hj]
      rw [Finset.sum_eq_single (i.val,w.length-i.val)]
      · simp
      · intro p _ hp
        rcases p with ⟨a,b⟩
        change (if a=i.val then _ else 0)*(if b=w.length-i.val then _ else 0)=0
        by_cases ha : a=i.val
        · have hb : b≠w.length-i.val := fun h ↦ hp (Prod.ext ha h)
          simp [ha,hb]
        · simp [ha]
      · intro hp
        exfalso
        apply hp
        exact Finset.mem_antidiagonal.mpr (by omega)
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hp
      by_cases ha : p.1=i.val
      · have hb : p.2≠w.length-i.val := by omega
        simp [ha,hb]
      · simp [ha]
  simp only [hOne]
  by_cases hj : j=w.length
  · simp only [hj,ite_true,crossoverWordReadoutProduct]
    rw [Fin.sum_univ_def]
  · simp [hj]

theorem crossoverWordPolynomialReadout_add {P Q : Polynomial CrossoverPositiveWordAlgebra}
    {f g : List (Fin 6)→ℚ} (hP : CrossoverWordPolynomialReadout P f) (hQ : CrossoverWordPolynomialReadout Q g) :
    CrossoverWordPolynomialReadout (P+Q) (fun w ↦ f w+g w) := by
  intro j w
  rw [Polynomial.coeff_add,MonoidAlgebra.coeff_add,Finsupp.add_apply,hP,hQ]
  split_ifs <;> simp

theorem crossoverWordPolynomialReadout_smul {P : Polynomial CrossoverPositiveWordAlgebra}
    {f : List (Fin 6)→ℚ} (a : ℚ) (hP : CrossoverWordPolynomialReadout P f) :
    CrossoverWordPolynomialReadout (a • P) (fun w ↦ a*f w) := by
  intro j w
  rw [Polynomial.coeff_smul,MonoidAlgebra.coeff_smul_apply,hP]
  split_ifs <;> simp [smul_eq_mul]

end NHBandPoisson
