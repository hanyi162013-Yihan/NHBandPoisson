module

public import NHBandPoisson.CrossoverArcEulerWordPairs
public import NHBandPoisson.CrossoverArcAlternatingMatrixWord

/-! The finite Euler trace words have the same even alternating
products as the continuum transfer. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem crossoverArcEuler_scaledWordProd {α : Type*} (δ : ℂ) (F : α→M) (w : List α) :
    (w.map (fun j ↦ δ • F j)).prod=δ^w.length • (w.map F).prod := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,ih,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,pow_succ']
    rw [mul_comm (δ^w.length) δ]

def crossoverArcEulerTraceWord (r s δ : ℂ) (p q : ℕ→ℂ) (w : List ℕ) : ℂ :=
  ((w.map (fun j ↦ δ • crossoverArcBipartiteLetter r s (p j,q j))).prod).trace

private theorem crossoverArcEulerTraceWord_eq_bipartite (r s δ : ℂ) (p q : ℕ→ℂ) (w : List ℕ) :
    crossoverArcEulerTraceWord r s δ p q w=
      δ^w.length*(crossoverArcBipartiteWord r s (w.map (fun j ↦ (p j,q j)))).trace := by
  unfold crossoverArcEulerTraceWord crossoverArcBipartiteWord
  rw [crossoverArcEuler_scaledWordProd,Matrix.trace_smul,List.map_map,smul_eq_mul]
  rfl

private theorem map_crossoverArcEuler_paired {α β : Type*} (w : List (α×α)) (F : α→β) :
    (w.flatMap (fun x ↦ [x.1,x.2])).map F=
      (w.map (fun x ↦ (F x.1,F x.2))).flatMap (fun x ↦ [x.1,x.2]) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem length_crossoverArcEuler_paired {α : Type*} (w : List (α×α)) :
    (w.flatMap (fun x ↦ [x.1,x.2])).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]; omega

theorem crossoverArcEulerTraceWord_pairs (r s δ : ℂ) (p q : ℕ→ℂ) (w : List (ℕ×ℕ)) :
    crossoverArcEulerTraceWord r s δ p q (w.flatMap (fun x ↦ [x.1,x.2])) =
      δ^(2*w.length)*(r*s)^w.length*
        ((w.map (fun x ↦ q x.1*p x.2)).prod+(w.map (fun x ↦ p x.1*q x.2)).prod) := by
  rw [crossoverArcEulerTraceWord_eq_bipartite,length_crossoverArcEuler_paired,
    map_crossoverArcEuler_paired,trace_crossoverArcBipartiteWord_pairs]
  simp only [List.length_map,List.map_map,Function.comp_def]
  ring

theorem crossoverArcEulerTraceWord_single_pairs (r s δ : ℂ) (p q : ℕ→ℂ)
    (x : ℕ) (w : List (ℕ×ℕ)) :
    crossoverArcEulerTraceWord r s δ p q (x::w.flatMap (fun y ↦ [y.1,y.2]))=0 := by
  rw [crossoverArcEulerTraceWord_eq_bipartite,List.map_cons,map_crossoverArcEuler_paired,
    trace_crossoverArcBipartiteWord_single_pairs,mul_zero]

end NHBandPoisson
