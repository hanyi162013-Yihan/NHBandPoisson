module

public import PeriodicBands.RectangularGraphSingularLog
public import PeriodicBands.RowGraphWhitening

/-! # D.2--D.3: the lower-half frame height, exact whitening and graph bound -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

def lowerFrameHeight {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ) : ℝ :=
  -Real.log (Q.conjTranspose * Q).det.re / 2

def lowerFrameNormalizer {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (CFC.sqrt (Q.conjTranspose * Q))⁻¹

theorem lowerFrameNormalizer_whitens {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (hQ : (Q.conjTranspose * Q).PosDef) :
    (lowerFrameNormalizer Q).conjTranspose * (Q.conjTranspose * Q) * lowerFrameNormalizer Q = 1 := by
  let E := CFC.sqrt (Q.conjTranspose * Q)
  let R := lowerFrameNormalizer Q
  have hE : E.PosDef := (hQ.isStrictlyPositive.sqrt).posDef
  have hSquare : E * E = Q.conjTranspose * Q := CFC.sqrt_mul_sqrt_self _ hQ.posSemidef.nonneg
  have hDet : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det _).mp hE.isUnit
  have hStar : R.conjTranspose = R := hE.inv.isHermitian
  have hRE : R * E = 1 := Matrix.nonsing_inv_mul E hDet
  have hER : E * R = 1 := Matrix.mul_nonsing_inv E hDet
  change R.conjTranspose * (Q.conjTranspose * Q) * R = 1
  rw [hStar, ← hSquare]
  calc
    _ = (R * E) * (E * R) := by noncomm_ring
    _ = 1 := by rw [hRE, hER, Matrix.one_mul]

theorem normalized_lower_frame_isometry {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (hQ : (Q.conjTranspose * Q).PosDef) :
    (Q * lowerFrameNormalizer Q).conjTranspose * (Q * lowerFrameNormalizer Q) = 1 := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (lowerFrameNormalizer Q).conjTranspose * (Q.conjTranspose * Q) * lowerFrameNormalizer Q := by
      simp only [Matrix.mul_assoc]
    _ = 1 := lowerFrameNormalizer_whitens Q hQ

theorem lower_frame_height_graph_identity {m n r : ℕ}
    (Q₁ : Matrix (Fin m) (Fin r) ℂ) (Q₂ : Matrix (Fin n) (Fin r) ℂ)
    (hFrame : Q₁.conjTranspose * Q₁ + Q₂.conjTranspose * Q₂ = 1)
    (hQ₂ : (Q₂.conjTranspose * Q₂).PosDef) :
    lowerFrameHeight Q₂ = rectangularGraphLogVolume (Q₁ * lowerFrameNormalizer Q₂) := by
  let R := lowerFrameNormalizer Q₂
  let X := Q₁ * R
  let Y := Q₂ * R
  have hY : Y.conjTranspose * Y = 1 := normalized_lower_frame_isometry Q₂ hQ₂
  have hGram : X.conjTranspose * X + Y.conjTranspose * Y = R.conjTranspose * R := by
    calc
      _ = R.conjTranspose * (Q₁.conjTranspose * Q₁ + Q₂.conjTranspose * Q₂) * R := by
        simp only [X, Y, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [hFrame, Matrix.mul_one]
  have hMat : 1 + X.conjTranspose * X = R.conjTranspose * R := by
    rw [hY] at hGram
    simpa only [add_comm] using! hGram
  have hWhite := lowerFrameNormalizer_whitens Q₂ hQ₂
  have hDet : (Q₂.conjTranspose * Q₂).det * (1 + X.conjTranspose * X).det = 1 := by
    have h := congrArg Matrix.det hWhite
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    rw [hMat, Matrix.det_mul]
    change (Q₂.conjTranspose * Q₂).det * (R.conjTranspose.det * R.det) = 1
    calc
      _ = R.conjTranspose.det * (Q₂.conjTranspose * Q₂).det * R.det := by ring
      _ = 1 := h
  have hPos := RCLike.pos_iff.mp hQ₂.det_pos
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at hPos
  have hEnergyPos := (RCLike.pos_iff.mp
    (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X)).det_pos).1
  change 0 < (1 + X.conjTranspose * X).det.re at hEnergyPos
  have hReal := congrArg Complex.re hDet
  simp only [Complex.mul_re, hPos.2, zero_mul, sub_zero, Complex.one_re] at hReal
  have hLog := congrArg Real.log hReal
  rw [Real.log_mul hPos.1.ne' hEnergyPos.ne', Real.log_one] at hLog
  rw [rectangularGraphLogVolume_column_gram]
  change -Real.log (Q₂.conjTranspose * Q₂).det.re / 2 = Real.log (1 + X.conjTranspose * X).det.re / 2
  linarith

theorem lower_frame_height_nonneg {m n r : ℕ}
    (Q₁ : Matrix (Fin m) (Fin r) ℂ) (Q₂ : Matrix (Fin n) (Fin r) ℂ)
    (hFrame : Q₁.conjTranspose * Q₁ + Q₂.conjTranspose * Q₂ = 1)
    (hQ₂ : (Q₂.conjTranspose * Q₂).PosDef) : 0 ≤ lowerFrameHeight Q₂ := by
  rw [lower_frame_height_graph_identity Q₁ Q₂ hFrame hQ₂, rectangularGraphLogVolume_singular_sum]
  exact div_nonneg (Finset.sum_nonneg (fun i _ => Real.log_nonneg (by
    nlinarith [sq_nonneg (matrixSingularValues (Q₁ * lowerFrameNormalizer Q₂) i)]))) (by norm_num)

theorem lower_frame_height_le_graph_D3 {m n r : ℕ}
    (Q₁ : Matrix (Fin m) (Fin r) ℂ) (Q₂ : Matrix (Fin n) (Fin r) ℂ)
    (hFrame : Q₁.conjTranspose * Q₁ + Q₂.conjTranspose * Q₂ = 1)
    (hQ₂ : (Q₂.conjTranspose * Q₂).PosDef) (M : Matrix (Fin m) (Fin n) ℂ) (hGraph : Q₁ = M * Q₂) :
    lowerFrameHeight Q₂ ≤ rectangularGraphLogVolume M := by
  rw [lower_frame_height_graph_identity Q₁ Q₂ hFrame hQ₂, hGraph, Matrix.mul_assoc]
  exact rectangular_graph_volume_frame_compression M (Q₂ * lowerFrameNormalizer Q₂)
    (normalized_lower_frame_isometry Q₂ hQ₂)

theorem lower_frame_height_basis_invariant {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (V : Matrix (Fin r) (Fin r) ℂ) (hV : V.conjTranspose * V = 1) :
    lowerFrameHeight (Q * V) = lowerFrameHeight Q := by
  have hVDet : V.conjTranspose.det * V.det = 1 := by rw [← Matrix.det_mul, hV, Matrix.det_one]
  have hDet : ((Q * V).conjTranspose * (Q * V)).det = (Q.conjTranspose * Q).det := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = (V.conjTranspose * (Q.conjTranspose * Q) * V).det := by
        congr 1
        simp only [Matrix.mul_assoc]
      _ = (Q.conjTranspose * Q).det * (V.conjTranspose.det * V.det) := by
        rw [Matrix.det_mul, Matrix.det_mul]
        ring
      _ = _ := by rw [hVDet, mul_one]
  simp only [lowerFrameHeight, hDet]

end PeriodicBands
