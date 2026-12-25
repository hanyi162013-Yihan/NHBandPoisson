module

public import PeriodicBands.OriginalMiddleLogRatioTail
public import PeriodicBands.EuclideanRowRestriction

/-! # Actual exterior coordinates, Gram norms and determinant overlaps of frames -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators ComplexOrder ComplexInnerProductSpace
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

theorem full_finite_minor_eq_det {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    minor r A (fullFiniteRowSet r) (fullFiniteRowSet r) = A.det := by
  let e := ofFinEmbEquiv.symm (fullFiniteRowSet r)
  let ep : Equiv.Perm (Fin r) := Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
  change (A.submatrix ep ep).det = A.det
  exact Matrix.det_submatrix_equiv_self ep A

theorem rectangular_minor_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [LinearOrder ι] [LinearOrder κ]
    (r : ℕ) (A : Matrix ι κ ℂ) (s : Set.powersetCard κ r) (t : Set.powersetCard ι r) :
    minor r A.conjTranspose s t = star (minor r A t s) := by
  unfold minor
  rw [← Matrix.det_conjTranspose]
  congr 1

def frameExteriorVector {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {r : ℕ}
    (Q : Matrix ι (Fin r) ℂ) : EuclideanSpace ℂ (Set.powersetCard ι r) :=
  WithLp.toLp 2 (fun I => minor r Q I (fullFiniteRowSet r))

theorem frame_exterior_inner_det {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {r : ℕ}
    (P Q : Matrix ι (Fin r) ℂ) :
    inner ℂ (frameExteriorVector P) (frameExteriorVector Q) = (P.conjTranspose * Q).det := by
  have h := minor_mul r P.conjTranspose Q (fullFiniteRowSet r) (fullFiniteRowSet r)
  rw [full_finite_minor_eq_det] at h
  simp only [rectangular_minor_adjoint] at h
  rw [h]
  simp only [frameExteriorVector, PiLp.inner_apply, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro I _
  change minor r Q I (fullFiniteRowSet r) * star (minor r P I (fullFiniteRowSet r)) = _
  exact mul_comm _ _

theorem frame_exterior_norm_square {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {r : ℕ}
    (Q : Matrix ι (Fin r) ℂ) : ‖frameExteriorVector Q‖ ^ 2 = (Q.conjTranspose * Q).det.re := by
  have h := congrArg Complex.re (frame_exterior_inner_det Q Q)
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] using h

theorem frame_exterior_isometry_unit {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {r : ℕ}
    (Q : Matrix ι (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) : ‖frameExteriorVector Q‖ = 1 := by
  have h := frame_exterior_norm_square Q
  rw [hQ, Matrix.det_one, Complex.one_re] at h
  nlinarith [norm_nonneg (frameExteriorVector Q)]

theorem frame_exterior_log_norm {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {r : ℕ}
    (Q : Matrix ι (Fin r) ℂ) (hQ : (Q.conjTranspose * Q).PosDef) :
    Real.log ‖frameExteriorVector Q‖ = frameGramLogVolume Q := by
  have hPositive : 0 < (Q.conjTranspose * Q).det.re := (RCLike.pos_iff.mp hQ.det_pos).1
  have hNorm := frame_exterior_norm_square Q
  have hNormPos : 0 < ‖frameExteriorVector Q‖ := by nlinarith [norm_nonneg (frameExteriorVector Q)]
  have hLog := congrArg Real.log hNorm
  rw [Real.log_pow] at hLog
  norm_num only [Nat.cast_ofNat] at hLog
  unfold frameGramLogVolume
  linarith

theorem compound_frame_exterior_vector {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [LinearOrder ι] [LinearOrder κ] {r : ℕ}
    (A : Matrix ι κ ℂ) (Q : Matrix κ (Fin r) ℂ) :
    (compound r A).toEuclideanLin (frameExteriorVector Q) = frameExteriorVector (A * Q) := by
  ext I
  simp only [to_euclidean_lin_apply_entry, frameExteriorVector, Matrix.mulVec,
    dotProduct, compound_apply]
  exact (minor_mul r A Q I (fullFiniteRowSet r)).symm

theorem frame_overlap_log_ratio_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {r : ℕ}
    (Y V : Matrix ι (Fin r) ℂ) (hY : (Y.conjTranspose * Y).PosDef)
    (hV : V.conjTranspose * V = 1) (hOverlap : (Y.conjTranspose * V).det ≠ 0) :
    0 ≤ frameGramLogVolume Y - Real.log ‖(Y.conjTranspose * V).det‖ := by
  have hNormBound := norm_inner_le_norm (𝕜 := ℂ) (frameExteriorVector Y) (frameExteriorVector V)
  rw [frame_exterior_inner_det, frame_exterior_isometry_unit V hV, mul_one] at hNormBound
  have hLog := Real.log_le_log (norm_pos_iff.mpr hOverlap) hNormBound
  rw [frame_exterior_log_norm Y hY] at hLog
  linarith

end PeriodicBands
