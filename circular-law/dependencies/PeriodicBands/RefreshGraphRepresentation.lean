module

public import PeriodicBands.RectangularCrossProductGraph
public import PeriodicBands.PolarInverseTraceBudget

/-! # The actual fresh-rectangle left inverse yields the refresh graph and height -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def refreshGraphMap {w l : ℕ} (U : Matrix (Fin w) (Fin l) ℂ) (I : Fin l ↪o Fin w)
    (B : Matrix (Fin w) (Fin l) ℂ) (L : Matrix (Fin w) (Fin w) ℂ) : Matrix (Fin w) (Fin w) ℂ :=
  U * (U.submatrix I id)⁻¹ * framePolarLeftInverse B * L

theorem refresh_graph_map_representation {w l r : ℕ}
    (U : Matrix (Fin w) (Fin l) ℂ) (I : Fin l ↪o Fin w) (hI : IsUnit (U.submatrix I id))
    (B : Matrix (Fin w) (Fin l) ℂ) (hB : (B.conjTranspose * B).PosDef)
    (L : Matrix (Fin w) (Fin w) ℂ) (A : Matrix (Fin l) (Fin r) ℂ) (Y : Matrix (Fin w) (Fin r) ℂ)
    (hEquation : L * Y = B * (U.submatrix I id) * A) :
    U * A = refreshGraphMap U I B L * Y := by
  have hLeft := frame_polar_left_inverse B hB
  have hChart := Matrix.nonsing_inv_mul (U.submatrix I id) ((Matrix.isUnit_iff_isUnit_det _).mp hI)
  symm
  unfold refreshGraphMap
  calc
    _ = U * (U.submatrix I id)⁻¹ * framePolarLeftInverse B * (L * Y) := by simp only [Matrix.mul_assoc]
    _ = U * (U.submatrix I id)⁻¹ * framePolarLeftInverse B * (B * (U.submatrix I id) * A) := by rw [hEquation]
    _ = U * A := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (framePolarLeftInverse B) B, hLeft, Matrix.one_mul,
        ← Matrix.mul_assoc (U.submatrix I id)⁻¹ (U.submatrix I id), hChart, Matrix.one_mul]

theorem split_frame_lower_gram_posDef_of_graph {w r : ℕ}
    (X Y : Matrix (Fin w) (Fin r) ℂ) (hFrame : X.conjTranspose * X + Y.conjTranspose * Y = 1)
    (M : Matrix (Fin w) (Fin w) ℂ) (hGraph : X = M * Y) : (Y.conjTranspose * Y).PosDef := by
  let K := Y.conjTranspose + X.conjTranspose * M
  have hLeft : K * Y = 1 := by
    dsimp only [K]
    rw [Matrix.add_mul, Matrix.mul_assoc, ← hGraph]
    simpa only [add_comm] using! hFrame
  exact left_inverse_column_gram_posDef Y K hLeft

theorem refresh_graph_map_volume_budget {w l : ℕ} (hlw : l ≤ w)
    (U : Matrix (Fin w) (Fin l) ℂ) (hU : U.conjTranspose * U = 1) (I : Fin l ↪o Fin w)
    (B : Matrix (Fin w) (Fin l) ℂ) (L : Matrix (Fin w) (Fin w) ℂ) :
    graphLogVolume (refreshGraphMap U I B L) ≤
      graphLogVolume (U.submatrix I id)⁻¹ + rectangularGraphLogVolume (framePolarLeftInverse B) + graphLogVolume L := by
  have hProduct := isometric_rectangular_product_graph_le hlw U hU (U.submatrix I id)⁻¹ (framePolarLeftInverse B * L)
  have hRight := rectangular_graph_volume_square_right_mul hlw (framePolarLeftInverse B) L
  change graphLogVolume (U * (U.submatrix I id)⁻¹ * framePolarLeftInverse B * L) ≤ _
  rw [Matrix.mul_assoc (U * (U.submatrix I id)⁻¹)]
  linarith

theorem uniform_refresh_chart_height_budget {w l : ℕ}
    (U : Matrix (Fin w) (Fin l) ℂ) (hU : U.conjTranspose * U = 1) :
    ∃ I : Fin l ↪o Fin w, IsUnit (U.submatrix I id) ∧
      ∀ B : Matrix (Fin w) (Fin l) ℂ, (B.conjTranspose * B).PosDef →
      ∀ T : ℝ, 0 ≤ T → ((B.conjTranspose * B)⁻¹).trace.re ≤ (l : ℝ) * T →
      ∀ L : Matrix (Fin w) (Fin w) ℂ, ∀ r : ℕ, ∀ A : Matrix (Fin l) (Fin r) ℂ,
      ∀ Y : Matrix (Fin w) (Fin r) ℂ,
      (U * A).conjTranspose * (U * A) + Y.conjTranspose * Y = 1 →
      L * Y = B * (U.submatrix I id) * A →
      (Y.conjTranspose * Y).PosDef ∧ lowerFrameHeight Y ≤
        (w : ℝ) * Real.log 2 + (l : ℝ) / 2 * Real.log (1 + T) + graphLogVolume L := by
  obtain ⟨I, hI, _, hCost⟩ := orthonormal_frame_has_controlled_coordinate_inverse U hU
  refine ⟨I, hI, ?_⟩
  intro B hB T hT hTrace L r A Y hFrame hEquation
  have hlw : l ≤ w := by simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective I I.injective
  have hGraph := refresh_graph_map_representation U I hI B hB L A Y hEquation
  have hY := split_frame_lower_gram_posDef_of_graph (U * A) Y hFrame (refreshGraphMap U I B L) hGraph
  have hHeight := lower_frame_height_le_graph_D3 (U * A) Y hFrame hY (refreshGraphMap U I B L) hGraph
  rw [rectangularGraphLogVolume_square_eq] at hHeight
  have hVolume := refresh_graph_map_volume_budget hlw U hU I B L
  have hInverse := frame_polar_left_inverse_trace_budget B hB hT hTrace
  refine ⟨hY, ?_⟩
  linarith

end PeriodicBands
