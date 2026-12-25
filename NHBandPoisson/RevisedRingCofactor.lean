module

public import NHBandPoisson.RevisedRingPairingBound

/-! The second inequality in (C.10). The factor n² occurs only for
the crossed pairing. The argument uses the exact signed sum on M. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedRing

variable {I : Type*} {n : ℕ}

def rowVar (M : EdgeMat I n) (i : Fin n) := ∑ j, M i j

def cofactorSum (K : EdgeMat I n) (w : Fin n → MvPolynomial I ℝ) :=
  ∑ i, (∑ j, absCoeff (constrainedAdj K i j) * w j) * w i

theorem cofactorSum_mono {w v : Fin n → MvPolynomial I ℝ} (K : EdgeMat I n)
    (hw : ∀ i, Nonneg (w i)) (h : ∀ i, Le (w i) (v i)) :
    Le (cofactorSum K w) (cofactorSum K v) := by
  refine Le.sum fun i _ ↦ ((Le.sum fun j _ ↦
    (h j).mul_left (absCoeff_nonneg (constrainedAdj K i j))).mul_right (hw i)).trans ?_
  exact (h i).mul_left (ColumnPoly.Nonneg.sum fun j _ ↦
    (absCoeff_nonneg _).mul ((hw _).mono (h _)))

theorem cofactorSum_scale (K : EdgeMat I n) (w : Fin n → MvPolynomial I ℝ) (x : ℝ) :
    cofactorSum K (fun i ↦ C x * w i) = C (x^2) * cofactorSum K w := by
  unfold cofactorSum
  rw [mul_sum, map_pow]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_mul, sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem adjMass_rowVar_sum {M : EdgeMat I n} (hM : M.IsSymm) :
    (∑ i, adjMass M i * rowVar M i) = C (n:ℝ) * M.det := by
  have hs : M.adjugate.transpose = M.adjugate := by rw [adjugate_transpose, hM.eq]
  have hs' (i j) : M.adjugate i j = M.adjugate j i :=
    congrArg (fun A ↦ A j i) hs
  have h (j : Fin n) : (∑ i, M.adjugate i j * rowVar M i) = M.det := by
    simp_rw [fun i ↦ hs' i j]
    simpa [rowVar] using adj_rowsum M (fun _ ↦ 1) j
  unfold adjMass
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, map_natCast]

theorem cofactorSum_rowVar {K M : EdgeMat I n}
    (hs : SignsAfterDeletion K M) (hm : HasBarrier M (fun _ ↦ 1)) (hM : M.IsSymm)
    (ho : ∀ i j, i ≠ j → AbsLe (-K i j) (-M i j)) :
    Le (cofactorSum K (rowVar M))
      (constrainedDet M * (∑ i, rowVar M i) + C ((n:ℝ)^2) * M.det) := by
  have hrow (i : Fin n) : Nonneg (rowVar M i) := by simpa [rowVar] using hm.row i
  have h := Le.sum (t := univ) (fun i _ ↦
    (constrainedAdj_bound hs hm ho i).mul_right (hrow i))
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, adjMass_rowVar_sum hM] at h
  rw [map_pow, sq, mul_assoc (C (n:ℝ))]
  exact h

/-- Step 2 of (C.10) in homogeneous form. The bound applies to arbitrary
nonnegative endpoint weights dominated by the row sums of M. -/
theorem cofactorSum_bound {K M : EdgeMat I n}
    (hs : SignsAfterDeletion K M) (hm : HasBarrier M (fun _ ↦ 1)) (hM : M.IsSymm)
    (ho : ∀ i j, i ≠ j → AbsLe (-K i j) (-M i j))
    {w : Fin n → MvPolynomial I ℝ} (hw : ∀ i, Nonneg (w i)) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ i, Le (C c * w i) (rowVar M i)) {T : MvPolynomial I ℝ}
    (hu : Le (∑ i, rowVar M i) T) {H : MvPolynomial I ℝ}
    (hH : Le (constrainedDet M) H) :
    Le (C (c^2) * cofactorSum K w) (H * T + C ((n:ℝ)^2) * M.det) := by
  have hT : Nonneg T := (ColumnPoly.Nonneg.sum (t := univ)
    (fun i _ ↦ by simpa [rowVar] using hm.row i : ∀ i ∈ univ, Nonneg (rowVar M i))).mono hu
  have hd : Nonneg (constrainedDet M) := by
    rw [constrainedDet_eq]
    exact ColumnPoly.Nonneg.sum fun i _ ↦ ColumnPoly.Nonneg.sum fun j _ ↦ hm.adj_nonneg i j
  rw [← cofactorSum_scale]
  exact (cofactorSum_mono K (fun i ↦ (ColumnPoly.Nonneg.const hc).mul (hw i)) hl).trans
    ((cofactorSum_rowVar hs hm hM ho).trans
      (((hu.mul_left hd).trans (hH.mul_right hT)).add (Le.refl _)))

end NHBandPoisson.RevisedRing
