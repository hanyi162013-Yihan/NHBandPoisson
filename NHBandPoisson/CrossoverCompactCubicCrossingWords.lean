module

public import NHBandPoisson.CrossoverCompactCubicTemporalSum
public import NHBandPoisson.CrossoverCompactCubicTensorMoment

/-! The scalar time contraction is the signed sum of the six
crossing matchings for each pair of adjacent cubic words. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

def crossoverCompactCubicPreviousWord : Fin 3→Fin 2 := ![0,0,1]
def crossoverCompactCubicCurrentWord : Fin 3→Fin 2 := ![0,1,1]

def crossoverCompactCubicWordPairing (C : Fin 2→Fin 2→ℝ) (a b : Fin 3→Fin 2) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 3),∏ i, C (a i) (b (σ i))

private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def swap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private theorem finset_permutations_three :
    (Finset.univ : Finset (Equiv.Perm (Fin 3)))=
      {1,swap01,swap02,swap12,swap01*swap12,swap12*swap01} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  decide

private theorem sum_perm_three (f : Equiv.Perm (Fin 3)→ℝ) :
    (∑ σ,f σ)=f 1+f swap01+f swap02+f swap12+f (swap01*swap12)+f (swap12*swap01) := by
  rw [finset_permutations_three]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  ring

theorem crossoverCompactCubicCrossing_eq_wordPairings (C : Fin 2→Fin 2→ℝ) :
    let a := crossoverCompactCubicPreviousWord
    let b := crossoverCompactCubicCurrentWord
    crossoverCompactCubicWordPairing C a a-crossoverCompactCubicWordPairing C a b-
      crossoverCompactCubicWordPairing C b a+crossoverCompactCubicWordPairing C b b=
      crossoverCompactCubicCrossing (C 0 0) (C 0 1) (C 1 0) (C 1 1) := by
  intro a b
  simp only [crossoverCompactCubicWordPairing,sum_perm_three,Fin.prod_univ_three,
    Equiv.Perm.one_apply,Equiv.Perm.mul_apply,swap01,swap02,swap12]
  norm_num [a,b,crossoverCompactCubicPreviousWord,crossoverCompactCubicCurrentWord,
    Equiv.swap_apply_def,crossoverCompactCubicCrossing]
  ring

def crossoverCompactCubicTraceTensor {k : ℕ} (c : Fin 3→Fin k×Fin k) : ℝ :=
  let H := crossoverCompactHermitianBasis k
  (H (c 0)*H (c 1)*H (c 2)).trace.re

theorem crossoverCompactCubicTraceTensor_comp_perm {k : ℕ} (c : Fin 3→Fin k×Fin k)
    (σ : Equiv.Perm (Fin 3)) :
    crossoverCompactCubicTraceTensor (c ∘ σ)=crossoverCompactCubicTraceTensor c := by
  let H := crossoverCompactHermitianBasis k
  let X := H (c 0)
  let Y := H (c 1)
  let Z := H (c 2)
  have hHerm (j : Fin 3) : (H (c j)).IsHermitian :=
    isHermitian_crossoverCompactFrobeniusCoordinates _
  have hRot (A B C : Matrix (Fin k) (Fin k) ℂ) :
      (B*C*A).trace.re=(A*B*C).trace.re := by rw [Matrix.trace_mul_comm (B*C) A,← Matrix.mul_assoc]
  have hRev : (Z*Y*X).trace.re=(X*Y*Z).trace.re :=
    (trace_re_hermitian_triple_reverse X Y Z (hHerm 0) (hHerm 1) (hHerm 2)).symm
  have hYX : (Y*X*Z).trace.re=(X*Y*Z).trace.re :=
    (hRot Z Y X).trans hRev
  have hXZ : (X*Z*Y).trace.re=(X*Y*Z).trace.re :=
    (hRot Y X Z).trans hYX
  have hCY : (Z*X*Y).trace.re=(X*Y*Z).trace.re :=
    (hRot Y Z X).trans (hRot X Y Z)
  have hσ := Finset.mem_univ σ
  rw [finset_permutations_three] at hσ
  simp only [Finset.mem_insert,Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [crossoverCompactCubicTraceTensor,Function.comp_apply,Equiv.Perm.one_apply,
      Equiv.Perm.mul_apply,swap01,swap02,swap12,Equiv.swap_apply_def]
  · exact hYX
  · exact hRev
  · exact hXZ
  · exact hRot X Y Z
  · exact hCY

theorem sum_sq_crossoverCompactCubicTraceTensor (k : ℕ) :
    (∑ c : Fin 3→Fin k×Fin k,(crossoverCompactCubicTraceTensor c)^2)=((k:ℝ)^3+k)/2 := by
  let J := Fin k×Fin k
  let e : (Fin 3→J) ≃ J×(J×J) :=
    { toFun c := (c 2,c 1,c 0)
      invFun p := ![p.2.2,p.2.1,p.1]
      left_inv := fun c ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  calc
    _ = ∑ p : J×(J×J),(crossoverCompactCubicTraceTensor (e.symm p))^2 := by
      apply Fintype.sum_equiv e
      intro c
      rw [e.symm_apply_apply c]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      exact sum_sq_crossoverCompactHermitianBasis_cubicTrace k

end NHBandPoisson
