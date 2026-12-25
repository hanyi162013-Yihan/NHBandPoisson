module

public import PeriodicBands.PositiveLogDetTrace

/-! # Rectangular volume compensated by the average inverse row-Gram trace -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def rectangularGraphLogVolume (A : Matrix ι κ ℂ) : ℝ :=
  Real.log (Matrix.det (1 + A * A.conjTranspose)).re / 2

def rectangularLogVolume (A : Matrix ι κ ℂ) : ℝ :=
  Real.log (Matrix.det (A * A.conjTranspose)).re / 2

theorem rectangularGraphLogVolume_column_gram (A : Matrix ι κ ℂ) :
    rectangularGraphLogVolume A = Real.log (Matrix.det (1 + A.conjTranspose * A)).re / 2 := by
  unfold rectangularGraphLogVolume
  rw [Matrix.det_one_add_mul_comm A A.conjTranspose]

theorem rectangularGraphLogVolume_square_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    rectangularGraphLogVolume A = graphLogVolume A := by
  rw [rectangularGraphLogVolume_column_gram, graphLogVolume_eq_half_log_gramEnergy]
  rfl

theorem rectangular_volume_inverse_gram_compensation (A : Matrix ι κ ℂ)
    (hGram : (A * A.conjTranspose).PosDef) {T : ℝ} (hT : 0 ≤ T)
    (hTrace : ((A * A.conjTranspose)⁻¹).trace.re ≤ (Fintype.card ι : ℝ) * T) :
    rectangularGraphLogVolume A - (Fintype.card ι : ℝ) / 2 * Real.log (1 + T) ≤
      rectangularLogVolume A := by
  let H := A * A.conjTranspose
  have hGramH : H.PosDef := hGram
  have hHUnit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hGram.isUnit
  have hFactor : 1 + H = H * (1 + H⁻¹) := by
    rw [mul_add, mul_one, Matrix.mul_nonsing_inv H hHUnit]
    abel
  have hDet : (1 + H).det = H.det * (1 + H⁻¹).det := by rw [hFactor, Matrix.det_mul]
  have hPos := RCLike.pos_iff.mp hGramH.det_pos
  have hInvPos := RCLike.pos_iff.mp
    (Matrix.PosDef.one.add_posSemidef hGramH.inv.posSemidef).det_pos
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at hPos hInvPos
  have hReal := congrArg Complex.re hDet
  simp only [Complex.mul_re, hPos.2, zero_mul, sub_zero] at hReal
  have hLog : Real.log (1 + H).det.re = Real.log H.det.re + Real.log (1 + H⁻¹).det.re := by
    rw [hReal, Real.log_mul hPos.1.ne' hInvPos.1.ne']
  have hBound := positive_log_det_one_add_le_trace_average H⁻¹ hGramH.inv.posSemidef hT hTrace
  change Real.log (1 + H).det.re / 2 - (Fintype.card ι : ℝ) / 2 * Real.log (1 + T) ≤ Real.log H.det.re / 2
  linarith

end PeriodicBands
