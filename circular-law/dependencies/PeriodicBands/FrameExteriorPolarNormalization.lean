module

public import PeriodicBands.NormalizedFrameExterior
public import PeriodicBands.PolarFrameGeometry

/-! # The Gaussian-normalized wedge is the actual exterior vector of its orthonormal polar frame -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators ComplexOrder MatrixOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem frame_exterior_right_factor {d r : ℕ} (Y : Matrix (Fin d) (Fin r) ℂ) (R : Matrix (Fin r) (Fin r) ℂ) :
    frameExteriorVector (Y * R) = R.det • frameExteriorVector Y := by
  have hOnly (J : Set.powersetCard (Fin r) r) : J = fullFiniteRowSet r :=
    Set.powersetCard.eq_iff_subset.mpr (Finset.subset_univ _)
  ext I
  have h := minor_mul r Y R I (fullFiniteRowSet r)
  have hSum : (∑ J : Set.powersetCard (Fin r) r, minor r Y I J * minor r R J (fullFiniteRowSet r)) =
      minor r Y I (fullFiniteRowSet r) * R.det := by
    rw [Finset.sum_eq_single (fullFiniteRowSet r)]
    · rw [full_finite_minor_eq_det]
    · intro J hJ hNe
      exact False.elim (hNe (hOnly J))
    · simp
  rw [hSum] at h
  change minor r (Y * R) I (fullFiniteRowSet r) = R.det * minor r Y I (fullFiniteRowSet r)
  exact h.trans (mul_comm _ _)

theorem normalized_frame_exterior_polar {d r : ℕ} (Y : Matrix (Fin d) (Fin r) ℂ)
    (hY : (Y.conjTranspose * Y).PosDef) :
    normalizedFrameExterior Y = frameExteriorVector (framePolarIsometry Y) := by
  let Q := framePolarIsometry Y
  let R := framePolarFactor Y
  have hFrame : Q.conjTranspose * Q = 1 := framePolarIsometry_isometry Y hY
  have hFactor : Q * R = Y := frame_polar_decomposition Y hY
  have hExt : frameExteriorVector Y = R.det • frameExteriorVector Q := by
    calc
      _ = frameExteriorVector (Q * R) := congrArg frameExteriorVector hFactor.symm
      _ = _ := frame_exterior_right_factor Q R
  have hNormY : ‖frameExteriorVector Y‖ = ‖R.det‖ := by
    rw [hExt, norm_smul, frame_exterior_isometry_unit Q hFrame, mul_one]
  have hPos := RCLike.pos_iff.mp (framePolarFactor_posDef Y hY).det_pos
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at hPos
  change 0 < R.det.re ∧ R.det.im = 0 at hPos
  have hDet : R.det = ((R.det.re : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hPos.2
  have hNormR : ‖R.det‖ = R.det.re := by
    calc
      _ = ‖((R.det.re : ℝ) : ℂ)‖ := congrArg norm hDet
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPos.1]
  have hScalar : ((‖frameExteriorVector Y‖⁻¹ : ℝ) : ℂ) * R.det = 1 := by
    rw [hNormY, hNormR, hDet, Complex.ofReal_inv]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hPos.1.ne')
  calc
    _ = ((‖frameExteriorVector Y‖⁻¹ : ℝ) : ℂ) • (R.det • frameExteriorVector Q) :=
      congrArg (fun v => ((‖frameExteriorVector Y‖⁻¹ : ℝ) : ℂ) • v) hExt
    _ = _ := by rw [smul_smul, hScalar, one_smul]

theorem normalized_frame_exterior_orthonormal_representation {d r : ℕ} (Y : Matrix (Fin d) (Fin r) ℂ)
    (hY : (Y.conjTranspose * Y).PosDef) :
    ∃ Q : Matrix (Fin d) (Fin r) ℂ, Q.conjTranspose * Q = 1 ∧ normalizedFrameExterior Y = frameExteriorVector Q :=
  ⟨framePolarIsometry Y, framePolarIsometry_isometry Y hY, normalized_frame_exterior_polar Y hY⟩

end PeriodicBands
