module

public import NHBandPoisson.CrossoverFiniteCausalBorder
public import NHBandPoisson.CrossoverArcEulerTransfer
public import Mathlib.Order.Prod.Lex.Basic

/-! Stack a fixed-dimensional transfer at each site of a causal grid. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {r : ℕ}
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "I[" n "]" => (Fin n ×ₗ Fin r)

def crossoverArcCausalGridStack (n : ℕ) (Y : ℕ→M) : Matrix I[n] (Fin r) ℂ :=
  fun i k ↦ Y (ofLex i).1.val (ofLex i).2 k

def crossoverArcCausalGridKernel (n : ℕ) (L : ℕ→M) : Matrix I[n] I[n] ℂ :=
  fun i j ↦ if (ofLex j).1<(ofLex i).1 then -L (ofLex j).1.val (ofLex i).2 (ofLex j).2 else 0

def crossoverArcCausalGridOutput (n : ℕ) (E : ℕ→M) : Matrix (Fin r) I[n] ℂ :=
  fun k j ↦ -E (ofLex j).1.val k (ofLex j).2

private theorem sum_crossoverArcCausalGrid {n : ℕ} (F : I[n]→ℂ) :
    (∑ j,F j)=∑ i : Fin n,∑ j : Fin r,F (toLex (i,j)) := by
  calc
    _ = ∑ p : Fin n×Fin r,F (toLex p) := ((toLex : (Fin n×Fin r) ≃ I[n]).sum_comp F).symm
    _ = _ := Fintype.sum_prod_type _

private theorem sum_crossoverArcCausalGrid_filter {n k : ℕ} (hk : k≤n) (F : ℕ→ℂ) :
    (∑ i : Fin n, if i.val<k then F i.val else 0)=∑ i ∈ Finset.range k,F i := by
  rw [show (∑ i : Fin n, if i.val<k then F i.val else 0)=
      ∑ i ∈ Finset.range n, if i<k then F i else 0 from
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if i<k then F i else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem crossoverArcCausalGridKernel_strict {n : ℕ} (L : ℕ→M) :
    ∀ i j : I[n], i≤j → crossoverArcCausalGridKernel n L i j=0 := by
  intro i j hij
  unfold crossoverArcCausalGridKernel
  rw [ite_eq_right]
  intro h
  exact (not_lt.mpr hij) (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

theorem crossoverArcCausalGridKernel_mul_stack {n : ℕ} (L Y : ℕ→M)
    (i : I[n]) (k : Fin r) :
    (crossoverArcCausalGridKernel n L*crossoverArcCausalGridStack n Y) i k=
      -((∑ j ∈ Finset.range (ofLex i).1.val,L j*Y j) (ofLex i).2 k) := by
  rw [Matrix.mul_apply,sum_crossoverArcCausalGrid,Matrix.sum_apply]
  have h (j : Fin n) :
      (∑ b : Fin r,crossoverArcCausalGridKernel n L i (toLex (j,b))*
        crossoverArcCausalGridStack n Y (toLex (j,b)) k)=
        if j.val<(ofLex i).1.val then -(L j.val*Y j.val) (ofLex i).2 k else 0 := by
    by_cases hj : j<(ofLex i).1
    · have hj' : j.val<(ofLex i).1.val := hj
      simp only [crossoverArcCausalGridKernel,crossoverArcCausalGridStack,ofLex_toLex,
        hj,hj',ite_true,Matrix.mul_apply,neg_mul,Finset.sum_neg_distrib]
    · have hj' : ¬j.val<(ofLex i).1.val := hj
      simp [crossoverArcCausalGridKernel,crossoverArcCausalGridStack,hj,hj']
  simp_rw [h]
  let F (j : ℕ) : ℂ := (L j*Y j) (ofLex i).2 k
  change (∑ j : Fin n, if j.val<(ofLex i).1.val then -(F j.val) else 0)=
    -(∑ j ∈ Finset.range (ofLex i).1.val,F j)
  rw [sum_crossoverArcCausalGrid_filter (ofLex i).1.isLt.le (fun j ↦ -F j),
    Finset.sum_neg_distrib]

theorem crossoverArcCausalGridOutput_mul_stack (n : ℕ) (E Y : ℕ→M) :
    (-crossoverArcCausalGridOutput n E)*crossoverArcCausalGridStack n Y=
      ∑ j ∈ Finset.range n,E j*Y j := by
  ext i k
  rw [Matrix.mul_apply,sum_crossoverArcCausalGrid,Matrix.sum_apply]
  simp only [crossoverArcCausalGridOutput,crossoverArcCausalGridStack,Matrix.neg_apply,
    ofLex_toLex,neg_neg,← Matrix.mul_apply]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (E j*Y j) i k) n

theorem det_one_add_crossoverArcCausalGridKernel (n : ℕ) (L : ℕ→M) :
    (1+crossoverArcCausalGridKernel n L).det=1 := by
  let K := crossoverArcCausalGridKernel n L
  have hK : ∀ i j : I[n], i≤j → K i j=0 := crossoverArcCausalGridKernel_strict L
  have hTri : (1+K).IsLowerTriangular := by
    intro i j hij
    change i<j at hij
    rw [Matrix.add_apply,Matrix.one_apply_ne hij.ne,hK i j hij.le,add_zero]
  change (1+K).det=1
  rw [Matrix.det_of_isLowerTriangular _ hTri]
  simp only [Matrix.add_apply,Matrix.one_apply_eq,hK _ _ le_rfl,add_zero,Finset.prod_const_one]

end NHBandPoisson
