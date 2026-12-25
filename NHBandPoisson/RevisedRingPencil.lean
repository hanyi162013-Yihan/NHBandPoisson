module

public import NHBandPoisson.RankOneDetAdjugate
public import NHBandPoisson.RevisedOpenMinor
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! The rank-one constraint in (C.6). Work in a polynomial ring in the
auxiliary variable u, so extraction of the first coefficient is exact
without any invertibility assumption on the edge matrix. -/

@[expose] public noncomputable section

open Matrix Polynomial Finset

namespace NHBandPoisson.RevisedRing

variable {R E : Type*} [CommRing R] [Fintype E] [DecidableEq E] {n : ℕ}

def pencil (M : Matrix E E R) : Matrix E E R[X] :=
  C.mapMatrix M + vecMulVec (fun _ ↦ 1) (fun _ ↦ X)

@[simp] theorem pencil_apply (M : Matrix E E R) (i j : E) :
    pencil M i j = C (M i j) + X := by simp [pencil, vecMulVec_apply]

/-- H in (C.6). -/
def constrainedDet (M : Matrix E E R) : R := (pencil M).det.coeff 1

/-- The entries of R* in (C.6). -/
def constrainedAdj (M : Matrix E E R) (i j : E) : R :=
  ((pencil M).adjugate i j).coeff 1

theorem constrainedDet_eq (M : Matrix E E R) :
    constrainedDet M = ∑ i, ∑ j, M.adjugate i j := by
  rw [constrainedDet, pencil, det_add_vecMulVec_eq_adjugate, ← RingHom.map_det,
    ← RingHom.map_adjugate, coeff_add, dotProduct]
  simp [finsetSum_coeff, mulVec, dotProduct, mul_coeff_one]

theorem pencil_adj_zero (M : Matrix E E R) (i j : E) :
    ((pencil M).adjugate i j).coeff 0 = M.adjugate i j := by
  let f : R[X] →+* R := Polynomial.evalRingHom 0
  have he : f.mapMatrix (pencil M) = M := by ext; simp [f]
  rw [coeff_zero_eq_eval_zero]
  change f.mapMatrix (pencil M).adjugate i j = _
  rw [RingHom.map_adjugate, he]

theorem pencil_minor (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin (n+1)) :
    (pencil M).submatrix i.succAbove i.succAbove =
      pencil (M.submatrix i.succAbove i.succAbove) := by ext; simp

theorem constrainedAdj_diag (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin (n+1)) :
    constrainedAdj M i i = constrainedDet (M.submatrix i.succAbove i.succAbove) := by
  rw [constrainedAdj, ColumnPoly.adj_diag, pencil_minor, constrainedDet]

theorem constrainedAdj_step (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) (j : Fin n) :
    constrainedAdj M i (i.succAbove j) =
      ∑ k, (-M i (i.succAbove k) * constrainedAdj (M.submatrix i.succAbove i.succAbove) k j -
        (M.submatrix i.succAbove i.succAbove).adjugate k j) := by
  rw [constrainedAdj, ColumnPoly.adj_step, pencil_minor, finsetSum_coeff]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [pencil_apply, neg_mul, add_mul, coeff_neg, coeff_add, coeff_C_mul, coeff_X_mul,
    pencil_adj_zero, constrainedAdj]
  ring

/-- The signed two-path sum is evaluated by extracting one coefficient of
the adjugate identity. This avoids having to sum the first pairing explicitly. -/
theorem constrainedAdj_rowsum (M : Matrix E E R) (i : E) :
    (∑ j, constrainedAdj M i j * (∑ k, M j k)) =
      constrainedDet M - (Fintype.card E : R) * ∑ j, M.adjugate i j := by
  have h := congrArg (fun p : R[X] ↦ p.coeff 1)
    (ColumnPoly.adj_rowsum (pencil M) (fun _ ↦ 1) i)
  simp only [mul_one, finsetSum_coeff, mul_coeff_one, pencil_adj_zero, pencil_apply] at h
  simp [coeff_C, sum_add_distrib, ← sum_mul] at h
  change _ = (pencil M).det.coeff 1 - _
  rw [eq_sub_iff_add_eq, ← h]
  unfold constrainedAdj
  ring

end NHBandPoisson.RevisedRing
