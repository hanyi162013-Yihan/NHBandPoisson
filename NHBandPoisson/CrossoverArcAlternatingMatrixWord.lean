module

public import NHBandPoisson.CrossoverArcCausalTraceFormula

/-! The trace of a causal matrix word is the sum of its two alternating
scalar words, with no contribution from odd words. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "P" => (Prod ℂ ℂ)

def crossoverArcBipartiteLetter (r s : ℂ) (p : P) : M :=
  crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p.1,p.2]

def crossoverArcBipartiteWord (r s : ℂ) (xs : List P) : M :=
  (xs.map (crossoverArcBipartiteLetter r s)).prod

theorem crossoverArcBipartiteLetter_mul (r s : ℂ) (a b : P) :
    crossoverArcBipartiteLetter r s a*crossoverArcBipartiteLetter r s b =
      Matrix.diagonal ![r*s*(a.2*b.1), r*s*(a.1*b.2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [crossoverArcBipartiteLetter, crossoverArcBipartiteCoupling, Matrix.mul_diagonal] <;>
    ring

theorem crossoverArcBipartiteWord_pairs (r s : ℂ) (xs : List (P×P)) :
    crossoverArcBipartiteWord r s (xs.flatMap (fun a ↦ [a.1,a.2])) =
      Matrix.diagonal ![
        (r*s)^xs.length*((xs.map (fun a ↦ a.1.2*a.2.1)).prod),
        (r*s)^xs.length*((xs.map (fun a ↦ a.1.1*a.2.2)).prod)] := by
  induction xs with
  | nil =>
    simp only [crossoverArcBipartiteWord, List.flatMap_nil, List.map_nil, List.prod_nil,
      List.length_nil, pow_zero, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, List.map_cons,
      List.prod_cons] at *
    change crossoverArcBipartiteLetter r s a.1*(crossoverArcBipartiteLetter r s a.2*
      crossoverArcBipartiteWord r s (xs.flatMap (fun a ↦ [a.1,a.2])))=_
    rw [← Matrix.mul_assoc, crossoverArcBipartiteLetter_mul, ih, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [pow_succ] <;> ring

theorem trace_crossoverArcBipartiteWord_pairs (r s : ℂ) (xs : List (P×P)) :
    (crossoverArcBipartiteWord r s (xs.flatMap (fun a ↦ [a.1,a.2]))).trace =
      (r*s)^xs.length*(((xs.map (fun a ↦ a.1.2*a.2.1)).prod)+
        ((xs.map (fun a ↦ a.1.1*a.2.2)).prod)) := by
  rw [crossoverArcBipartiteWord_pairs, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp <;> ring

theorem trace_crossoverArcBipartiteWord_single_pairs (r s : ℂ) (a : P) (xs : List (P×P)) :
    (crossoverArcBipartiteWord r s (a::xs.flatMap (fun a ↦ [a.1,a.2]))).trace=0 := by
  change (crossoverArcBipartiteLetter r s a*
    crossoverArcBipartiteWord r s (xs.flatMap (fun a ↦ [a.1,a.2]))).trace=0
  rw [crossoverArcBipartiteWord_pairs, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
    Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_diagonal]
  simp [crossoverArcBipartiteLetter, crossoverArcBipartiteCoupling, Matrix.mul_diagonal]

end NHBandPoisson
