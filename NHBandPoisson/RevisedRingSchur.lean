module

public import NHBandPoisson.RevisedRingPencil
public import NHBandPoisson.RevisedOpenInsertion

/-! Elimination of the leftmost edge in the chain obtained by cutting
the ring. The identities hold over a commutative ring. In particular,
the weight of a block need not be invertible. -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedOpen NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedRing

variable {n : ℕ} {R : Type*} [CommRing R]

abbrev Square (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R

def tailMat (A : Square R (n+1)) := A.submatrix Fin.succ Fin.succ

def atHead (x : R) : Fin (n+1) → R := Fin.cons x (fun _ ↦ 0)

def headBump (A : Square R (n+1)) (x : R) : Square R (n+1) :=
  A + vecMulVec (atHead x) (atHead 1)

def rankGain (A : Square R n) (v : Fin n → R) := (A + vecMulVec v v).det - A.det

theorem rankGain_eq (A : Square R n) (v : Fin n → R) :
    rankGain A v = quadraticAdj A v := by
  rw [rankGain, det_add_vecMulVec_eq_adjugate, add_sub_cancel_left]
  unfold quadraticAdj dotProduct mulVec
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

theorem rankGain_one (A : Square R n) : rankGain A (fun _ ↦ 1) = constrainedDet A := by
  simp [rankGain_eq, quadraticAdj, constrainedDet_eq]

theorem headBump_det (A : Square R (n+1)) (x : R) :
    (headBump A x).det = A.det + x * (tailMat A).det := by
  have h : (0 : Fin (n+1)).succAbove = Fin.succ := funext Fin.zero_succAbove
  rw [headBump, det_add_vecMulVec_eq_adjugate]
  simp [mulVec, dotProduct, Fin.sum_univ_succ, atHead, adj_diag, h, tailMat, mul_comm]

theorem headBump_rankGain (A : Square R (n+1)) (x : R) (v : Fin (n+1) → R) :
    rankGain (headBump A x) v = rankGain A v + x * rankGain (tailMat A) (v ∘ Fin.succ) := by
  have he : headBump A x + vecMulVec v v = headBump (A + vecMulVec v v) x :=
    add_right_comm _ _ _
  have ht : tailMat (A + vecMulVec v v) =
      tailMat A + vecMulVec (v ∘ Fin.succ) (v ∘ Fin.succ) := rfl
  rw [rankGain, he, headBump_det, headBump_det, ht, rankGain, rankGain]
  ring

theorem border_rankGain (A : Square R n) (x t : R) (v : Fin n → R) :
    rankGain (border A x 0 0) (Fin.cons t v) = t^2 * A.det + x * rankGain A v := by
  have he : headBump (border A 0 0 0) x = border A x 0 0 := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [headBump,border,atHead,vecMulVec_apply]
  rw [← he, headBump_rankGain, tailMat, border_delete]
  have hv : ((Fin.cons t v : Fin (n+1) → R) ∘ Fin.succ) = v := by ext; simp
  rw [hv, rankGain_eq, quadraticAdj, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h : (0 : Fin (n+1)).succAbove = Fin.succ := funext Fin.zero_succAbove
  have hj (i : Fin (n+1)) (j : Fin n) : (border A 0 0 0).adjugate i j.succ = 0 := by
    rw [adjugate_apply]
    apply det_eq_zero_of_row_eq_zero 0
    intro k
    rw [Matrix.updateRow_ne (Fin.succ_ne_zero j).symm]
    cases k using Fin.cases <;> simp [border]
  have hi (i : Fin n) : (border A 0 0 0).adjugate i.succ 0 = 0 := by
    rw [adjugate_apply]
    apply det_eq_zero_of_column_eq_zero 0
    intro k
    cases k using Fin.cases <;> simp [border, Matrix.updateRow_apply]
  simp [hj, hi, Fin.sum_univ_succ, adj_diag, h, border_delete, sq]

/-- Add the local two-edge block [a,b;b,c] to the left of the old chain. -/
def extend (A : Square R (n+1)) (a b c : R) : Square R (n+2) :=
  border (headBump A c) a (atHead b) (atHead b)

def shear (A : Square R (n+2)) (r : R) : Square R (n+2) :=
  let j := (0 : Fin (n+1)).succ
  let B := A.updateRow j (A j + r • A 0)
  B.updateCol j (fun i ↦ B i j + r • B i 0)

theorem shear_det (A : Square R (n+2)) (r : R) : (shear A r).det = A.det := by
  unfold shear
  dsimp only
  rw [det_updateCol_add_smul_self _ (Fin.succ_ne_zero _) r,
    det_updateRow_add_smul_self _ (Fin.succ_ne_zero _) r]

theorem shear_extend (A : Square R (n+1)) (a b c r : R) (hr : b = a*r) :
    shear (extend A a b c) (-r) = border (headBump A (c-b*r)) a 0 0 := by
  subst b
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [shear,extend,border]
  · rename_i j
    cases j using Fin.cases <;>
      simp [shear,extend,border,atHead,Fin.succ_succ_ne_one]
    all_goals ring
  · rename_i i
    cases i using Fin.cases <;>
      simp [shear,extend,border,atHead,Fin.succ_succ_ne_one,Matrix.updateRow_apply]
    all_goals ring
  · rename_i i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [shear,extend,border,atHead,Fin.succ_succ_ne_one,headBump,vecMulVec_apply,Matrix.updateRow_apply]
    all_goals ring

def testVec (t : R) : Fin (n+1) → R := Fin.cons t (fun _ ↦ 1)

theorem shear_test (A : Square R (n+2)) (t r : R) :
    shear (A + vecMulVec (testVec t) (testVec t)) (-r) =
      shear A (-r) + vecMulVec (Fin.cons t (testVec (1-r*t)))
        (Fin.cons t (testVec (1-r*t))) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [shear, testVec, vecMulVec_apply]
  · rename_i j
    cases j using Fin.cases <;>
      simp [shear, testVec, Fin.succ_succ_ne_one, vecMulVec_apply]
    all_goals ring
  · rename_i i
    cases i using Fin.cases <;>
      simp [shear, testVec, Fin.succ_succ_ne_one, vecMulVec_apply, Matrix.updateRow_apply]
    all_goals ring
  · rename_i i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [shear, testVec, Fin.succ_succ_ne_one, vecMulVec_apply, Matrix.updateRow_apply]
    all_goals ring

theorem extend_det (A : Square R (n+1)) (a b c r : R) (hr : b = a*r) :
    (extend A a b c).det = a * (A.det + (c-b*r) * (tailMat A).det) := by
  rw [← shear_det _ (-r), shear_extend A a b c r hr, border_mark, headBump_det]

theorem extend_rankGain (A : Square R (n+1)) (a b c r t : R) (hr : b = a*r) :
    rankGain (extend A a b c) (testVec t) =
      t^2 * (A.det + (c-b*r) * (tailMat A).det) +
      a * (rankGain A (testVec (1-r*t)) + (c-b*r) * constrainedDet (tailMat A)) := by
  unfold rankGain
  rw [← shear_det _ (-r), shear_test, ← shear_det (extend A a b c) (-r), shear_extend A a b c r hr]
  rw [← rankGain, border_rankGain, headBump_det, headBump_rankGain]
  have he : (testVec (1-r*t) ∘ Fin.succ : Fin n → R) = fun _ ↦ 1 := by ext; simp [testVec]
  rw [he, rankGain_one, rankGain]

end NHBandPoisson.RevisedRing
