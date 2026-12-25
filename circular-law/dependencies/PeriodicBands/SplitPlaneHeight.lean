module

public import PeriodicBands.FrameGramLogVolume
public import PeriodicBands.RefreshGraphRepresentation

/-! # Plane height for the unnormalized output of an actual transfer word -/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def splitPlaneHeight {w r : ℕ} (X Y : Matrix (Fin w) (Fin r) ℂ) : ℝ :=
  Real.log (X.conjTranspose * X + Y.conjTranspose * Y).det.re / 2 -
    Real.log (Y.conjTranspose * Y).det.re / 2

def splitPlaneNormalizer {w r : ℕ} (X Y : Matrix (Fin w) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (CFC.sqrt (X.conjTranspose * X + Y.conjTranspose * Y))⁻¹

theorem positive_gram_normalizer_whitens {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (hG : G.PosDef) :
    ((CFC.sqrt G)⁻¹).conjTranspose * G * (CFC.sqrt G)⁻¹ = 1 := by
  let E := CFC.sqrt G
  let R := E⁻¹
  have hE : E.PosDef := hG.isStrictlyPositive.sqrt.posDef
  have hSquare : E * E = G := CFC.sqrt_mul_sqrt_self _ hG.posSemidef.nonneg
  have hDet := (Matrix.isUnit_iff_isUnit_det _).mp hE.isUnit
  have hStar : R.conjTranspose = R := hE.inv.isHermitian
  have hRE : R * E = 1 := Matrix.nonsing_inv_mul E hDet
  have hER : E * R = 1 := Matrix.mul_nonsing_inv E hDet
  change R.conjTranspose * G * R = 1
  rw [hStar, ← hSquare]
  calc
    _ = (R * E) * (E * R) := by noncomm_ring
    _ = 1 := by rw [hRE, hER, Matrix.one_mul]

theorem split_plane_normalizer_isUnit {w r : ℕ} (X Y : Matrix (Fin w) (Fin r) ℂ)
    (hG : (X.conjTranspose * X + Y.conjTranspose * Y).PosDef) : IsUnit (splitPlaneNormalizer X Y) := by
  exact hG.isStrictlyPositive.sqrt.posDef.inv.isUnit

theorem normalized_split_plane_isometry {w r : ℕ} (X Y : Matrix (Fin w) (Fin r) ℂ)
    (hG : (X.conjTranspose * X + Y.conjTranspose * Y).PosDef) :
    (X * splitPlaneNormalizer X Y).conjTranspose * (X * splitPlaneNormalizer X Y) +
      (Y * splitPlaneNormalizer X Y).conjTranspose * (Y * splitPlaneNormalizer X Y) = 1 := by
  calc
    _ = (splitPlaneNormalizer X Y).conjTranspose * (X.conjTranspose * X + Y.conjTranspose * Y) *
        splitPlaneNormalizer X Y := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := positive_gram_normalizer_whitens _ hG

theorem normalized_split_plane_height {w r : ℕ} (X Y : Matrix (Fin w) (Fin r) ℂ)
    (hG : (X.conjTranspose * X + Y.conjTranspose * Y).PosDef)
    (hY : (Y.conjTranspose * Y).PosDef) :
    lowerFrameHeight (Y * splitPlaneNormalizer X Y) = splitPlaneHeight X Y := by
  let R := splitPlaneNormalizer X Y
  let N := Matrix.fromRows X Y
  have hN : N.conjTranspose * N = X.conjTranspose * X + Y.conjTranspose * Y := by
    simp only [N, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  have hNG : (N.conjTranspose * N).PosDef := hN.symm ▸ hG
  have hR := split_plane_normalizer_isUnit X Y hG
  have hFull := frame_gram_right_factor_log N R hNG hR
  have hLower := frame_gram_right_factor_log Y R hY hR
  have hGram : (N * R).conjTranspose * (N * R) = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = R.conjTranspose * (N.conjTranspose * N) * R := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hN]; exact positive_gram_normalizer_whitens _ hG
  simp only [frameGramLogVolume, hGram, Matrix.det_one, Complex.one_re, Real.log_one, zero_div, hN] at hFull
  unfold frameGramLogVolume at hLower
  change -Real.log ((Y * R).conjTranspose * (Y * R)).det.re / 2 = _
  unfold splitPlaneHeight
  linarith

theorem split_plane_lower_gram_posDef_of_graph {w r : ℕ} (X Y : Matrix (Fin w) (Fin r) ℂ)
    (hG : (X.conjTranspose * X + Y.conjTranspose * Y).PosDef)
    (M : Matrix (Fin w) (Fin w) ℂ) (hGraph : X = M * Y) : (Y.conjTranspose * Y).PosDef := by
  let G := X.conjTranspose * X + Y.conjTranspose * Y
  let K := G⁻¹ * (X.conjTranspose * M + Y.conjTranspose)
  have hLeft : K * Y = 1 := by
    change (G⁻¹ * (X.conjTranspose * M + Y.conjTranspose)) * Y = 1
    rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_assoc, ← hGraph]
    exact Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  exact left_inverse_column_gram_posDef Y K hLeft

theorem split_plane_height_le_graph {w r : ℕ} (X Y : Matrix (Fin w) (Fin r) ℂ)
    (hG : (X.conjTranspose * X + Y.conjTranspose * Y).PosDef)
    (M : Matrix (Fin w) (Fin w) ℂ) (hGraph : X = M * Y) :
    0 ≤ splitPlaneHeight X Y ∧ splitPlaneHeight X Y ≤ graphLogVolume M := by
  have hY := split_plane_lower_gram_posDef_of_graph X Y hG M hGraph
  have hFrame := normalized_split_plane_isometry X Y hG
  have hRight : X * splitPlaneNormalizer X Y = M * (Y * splitPlaneNormalizer X Y) := by
    rw [hGraph, Matrix.mul_assoc]
  have hNormY := split_frame_lower_gram_posDef_of_graph _ _ hFrame M hRight
  have hLower := lower_frame_height_le_graph_D3 _ _ hFrame hNormY M hRight
  rw [rectangularGraphLogVolume_square_eq, normalized_split_plane_height X Y hG hY] at hLower
  have hNonneg := lower_frame_height_nonneg _ _ hFrame hNormY
  rw [normalized_split_plane_height X Y hG hY] at hNonneg
  exact ⟨hNonneg, hLower⟩

end PeriodicBands
