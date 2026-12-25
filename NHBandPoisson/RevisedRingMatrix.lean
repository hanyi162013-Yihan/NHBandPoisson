module

public import NHBandPoisson.RevisedRingCut
public import NHBandPoisson.RevisedRingCutChain
public import NHBandPoisson.RevisedRingDeterminant

/-! Periodic edge forms of Appendix C.6. Block k acts on the two oriented
edges k−1 and k. After rotation, removing the first block leaves the
chain considered in the previous module. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {I : Type*} {n : ℕ}

def entry [NeZero n] (B : Block) (k i j : Fin n) : ℝ :=
  if i = k-1 then
    (if j = k-1 then B.a else 0) + (if j = k then B.b else 0)
  else if i = k then
    (if j = k-1 then B.b else 0) + (if j = k then B.c else 0)
  else 0

def ringMatrix [NeZero n] (w : Fin n → MvPolynomial I ℝ) (B : Fin n → Block) : EdgeMat I n :=
  Matrix.of fun i j ↦ ∑ k, w k * C (entry (B k) k i j)

theorem succ_sub_one (k : Fin n) : k.succ - 1 = k.castSucc := by
  rw [sub_eq_iff_eq_add]
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Fin.val_castSucc,
    Nat.mod_eq_of_lt (Nat.succ_lt_succ k.isLt), Fin.val_succ]

abbrev rotate [NeZero n] (p : Fin n) := Equiv.addLeft p

theorem entry_rotate (p : Fin (n+1)) (B : Block) (k : Fin n) (i j : Fin (n+1)) :
    entry B (rotate p k.succ) (rotate p i) (rotate p j) = B.entry k i j := by
  simp [entry, Block.entry, rotate, add_sub_assoc, succ_sub_one]

theorem ringMatrix_rotate (w : Fin (n+1) → MvPolynomial I ℝ) (B : Fin (n+1) → Block)
    (p : Fin (n+1)) (i j : Fin (n+1)) :
    ringMatrix w B (rotate p i) (rotate p j) =
      w p * C (entry (B p) p (rotate p i) (rotate p j)) +
      fullMatrix (w ∘ rotate p ∘ Fin.succ) (B ∘ rotate p ∘ Fin.succ) i j := by
  rw [ringMatrix, Matrix.of_apply, ← Equiv.sum_comp (rotate p), Fin.sum_univ_succ]
  have h : rotate p 0 = p := add_zero _
  simp only [h, entry_rotate, fullMatrix, Matrix.of_apply, Function.comp_apply]

theorem ringMatrix_delete_signs (w : Fin (n+1) → MvPolynomial I ℝ) (B : Fin (n+1) → Block) :
    SignsAfterDeletion (ringMatrix w B) (ringMatrix w (Block.zForm ∘ B)) := by
  intro p
  let D := B ∘ rotate p ∘ Fin.succ
  obtain ⟨u,hu,hk⟩ := sign_sequence D
  refine ⟨u ∘ (rotate p).symm, fun _ ↦ hu _, ?_⟩
  intro i j hi hj
  obtain ⟨i,rfl⟩ := (rotate p).surjective i
  obtain ⟨j,rfl⟩ := (rotate p).surjective j
  rw [ringMatrix_rotate, ringMatrix_rotate, mul_add]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  · have hs (h : i = j) : u i * u j = 1 := by
      subst j; rw [← sq, ← sq_abs, hu, one_pow]
    by_cases hl : rotate p i = p-1
    · by_cases hr : rotate p j = p-1
      · have he : i = j := (rotate p).injective (hl.trans hr.symm)
        simp [entry,hl,hr,hs he,Block.zForm,show p-1 ≠ p by exact hl ▸ hi]
      · simp only [entry, ite_eq_left hl,ite_eq_right hr,ite_eq_right hj,add_zero,map_zero,mul_zero]
    · simp only [entry,ite_eq_right hl,ite_eq_right hi,map_zero,mul_zero]
  · simp only [fullMatrix, Matrix.of_apply, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [(D k).entry_sign k u hu (hk k), map_mul, mul_left_comm]
    rfl

theorem ringMatrix_cut (S : Fin (n+1) → ℝ) (B : Fin (n+1) → Block) (p : Fin (n+1)) :
    ((cutAt p).toRingHom.mapMatrix (ringMatrix (weightedVar S) B)).submatrix (rotate p)
      (rotate p) =
      fullMatrix (weightedVar S ∘ rotate p ∘ Fin.succ) (B ∘ rotate p ∘ Fin.succ) := by
  apply Matrix.ext
  intro i j
  change cutAt p (ringMatrix (weightedVar S) B (rotate p i) (rotate p j)) = _
  rw [ringMatrix_rotate]
  simp only [weightedVar, map_add, map_mul, cutAt_C, cutAt_X, ↓reduceIte, mul_zero, zero_mul,
    zero_add, fullMatrix, Matrix.of_apply, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp [weightedVar]

theorem ringMatrix_degree [NeZero n] (S : Fin n → ℝ) (B : Fin n → Block) (i j : Fin n) :
    (ringMatrix (weightedVar S) B i j).totalDegree ≤ 1 := by
  rw [ringMatrix, Matrix.of_apply]
  refine totalDegree_finsetSum_le fun k _ ↦ ?_
  rw [weightedVar]
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add_right (totalDegree_mul _ _) _).trans
  simp

theorem ringMatrix_compare {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (S : Fin (n+1) → ℝ)
    (B : Fin (n+1) → Block) (hS : ∀ i, 0 ≤ S i) (hB : ∀ k, Regular (B k) ρ) :
    Le (constrainedDet (ringMatrix (weightedVar S) (Block.zForm ∘ B)))
      (C (chainPrice ρ) * constrainedDet (ringMatrix (weightedVar S) B)) := by
  have hdeg (D : Fin (n+1) → Block) :=
    constrainedDet_degree _ (ringMatrix_degree S D)
  apply le_of_cutAt
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (hdeg _)
  · rw [Fintype.card_fin]
    apply Nat.lt_succ_of_le
    exact (totalDegree_mul _ _).trans (by simpa using hdeg B)
  intro p
  rw [map_mul,cutAt_C,cutAt_constrainedDet,cutAt_constrainedDet,
    ← constrainedDet_reindex _ (rotate p), ringMatrix_cut,
    ← constrainedDet_reindex ((cutAt p).toRingHom.mapMatrix _) (rotate p), ringMatrix_cut]
  exact cutChain_compare _ _ (fun i ↦ (ColumnPoly.Nonneg.const (hS _)).mul
    (ColumnPoly.Nonneg.var _)) (fun _ ↦ hB _) hρ hρ'

end NHBandPoisson.RevisedRing
