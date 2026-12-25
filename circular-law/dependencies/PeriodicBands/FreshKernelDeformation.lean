module

public import PeriodicBands.KernelDeformationGraph
public import PeriodicBands.VarianceScaleGraphBudget

/-! # The fresh-square deformation has the required retained-volume budget -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def kernelOutsideDeformation {w n : ℕ} (D : Matrix (Fin w) (Fin w) ℂ) (I : Finset (Fin w))
    (hI : I.card = n) (Q : Matrix (Fin w) (Fin (w - n)) ℂ)
    (Zoff : Matrix (Fin (w - n)) (Fin w) ℂ) : Matrix (Fin (w - n)) (Fin (w - n)) ℂ :=
  (D.submatrix (orderedComplementEmbedding I hI) id + Zoff) * Q

def freshKernelDeformation {w n : ℕ} (D : Matrix (Fin w) (Fin w) ℂ) (I : Finset (Fin w))
    (hI : I.card = n) (Q : Matrix (Fin w) (Fin (w - n)) ℂ)
    (Zoff : Matrix (Fin (w - n)) (Fin w) ℂ) (c : Fin (w - n) ↪o Fin w) :
    Matrix (Fin (w - n)) (Fin (w - n)) ℂ :=
  (((Real.sqrt ((w : ℝ) / (w - n : ℕ)) : ℝ) : ℂ) • kernelOutsideDeformation D I hI Q Zoff) * (Q.submatrix c id)⁻¹

theorem kernel_outside_deformation_graph_volume {w n : ℕ}
    (D : Matrix (Fin w) (Fin w) ℂ) (I : Finset (Fin w)) (hI : I.card = n)
    (Z : Matrix (Fin n) (Fin w) ℂ) (Q : Matrix (Fin w) (Fin (w - n)) ℂ)
    (hQ : Q.conjTranspose * Q = 1)
    (hKernel : (Z + D.submatrix (I.orderEmbOfFin hI) id) * Q = 0)
    (Zoff : Matrix (Fin (w - n)) (Fin w) ℂ) :
    graphLogVolume (kernelOutsideDeformation D I hI Q Zoff) ≤
      graphLogVolume (whitenedComplement D I) + (3 / 2 : ℝ) * (w - n : ℕ) * Real.log 2 +
        (∑ i, ∑ j, ‖Z i j‖ ^ 2) / 2 + (∑ i, ∑ j, ‖Zoff i j‖ ^ 2) / 2 := by
  have hD := kernel_deformation_graph_volume_le (Nat.sub_le w n) D I hI Z Q hQ hKernel
  rw [rectangularGraphLogVolume_square_eq] at hD
  have hNoise := (graphLogVolume_le_half_energy (Zoff * Q)).trans
    (div_le_div_of_nonneg_right (orthonormal_frame_noise_energy_le Zoff Q hQ) (by norm_num : (0 : ℝ) ≤ 2))
  have hAdd := graphLogVolume_add_le ((D.submatrix (orderedComplementEmbedding I hI) id) * Q) (Zoff * Q)
  simp only [Fintype.card_fin] at hAdd
  rw [kernelOutsideDeformation, Matrix.add_mul]
  linarith

theorem fresh_kernel_deformation_graph_budget_of_chart {w n : ℕ} (hn : n < w)
    (D : Matrix (Fin w) (Fin w) ℂ) (I : Finset (Fin w)) (hI : I.card = n)
    (Z : Matrix (Fin n) (Fin w) ℂ) (Q : Matrix (Fin w) (Fin (w - n)) ℂ)
    (hQ : Q.conjTranspose * Q = 1)
    (hKernel : (Z + D.submatrix (I.orderEmbOfFin hI) id) * Q = 0)
    (Zoff : Matrix (Fin (w - n)) (Fin w) ℂ) (c : Fin (w - n) ↪o Fin w)
    (hInverse : graphLogVolume (Q.submatrix c id)⁻¹ ≤ (w : ℝ) * Real.log 2) :
    graphLogVolume (freshKernelDeformation D I hI Q Zoff c) ≤
      graphLogVolume (whitenedComplement D I) +
        (∑ i, ∑ j, ‖Z i j‖ ^ 2) / 2 + (∑ i, ∑ j, ‖Zoff i j‖ ^ 2) / 2 +
        ((5 * Real.log 2 + 1) / 2) * w := by
  have hF := kernel_outside_deformation_graph_volume D I hI Z Q hQ hKernel Zoff
  have hScale := fresh_variance_deformation_graph_budget (Nat.sub_pos_of_lt hn)
    (kernelOutsideDeformation D I hI Q Zoff) (Q.submatrix c id)⁻¹ (w := w)
  have hLog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hDimLog := mul_le_mul_of_nonneg_right
    (show ((w - n : ℕ) : ℝ) ≤ w from by exact_mod_cast Nat.sub_le w n) hLog2
  change graphLogVolume ((((Real.sqrt ((w : ℝ) / (w - n : ℕ)) : ℝ) : ℂ) •
    kernelOutsideDeformation D I hI Q Zoff) * (Q.submatrix c id)⁻¹) ≤ _
  nlinarith

theorem fresh_kernel_deformation_graph_budget {w n : ℕ} (hn : n < w)
    (D : Matrix (Fin w) (Fin w) ℂ) (I : Finset (Fin w)) (hI : I.card = n)
    (Z : Matrix (Fin n) (Fin w) ℂ) (Q : Matrix (Fin w) (Fin (w - n)) ℂ)
    (hQ : Q.conjTranspose * Q = 1)
    (hKernel : (Z + D.submatrix (I.orderEmbOfFin hI) id) * Q = 0)
    (Zoff : Matrix (Fin (w - n)) (Fin w) ℂ) :
    ∃ c : Fin (w - n) ↪o Fin w, IsUnit (Q.submatrix c id) ∧
      Real.exp (-(Real.log 2 / 2) * w) ≤ ‖(Q.submatrix c id).det‖ ∧
      graphLogVolume (freshKernelDeformation D I hI Q Zoff c) ≤
        graphLogVolume (whitenedComplement D I) +
          (∑ i, ∑ j, ‖Z i j‖ ^ 2) / 2 + (∑ i, ∑ j, ‖Zoff i j‖ ^ 2) / 2 +
          ((5 * Real.log 2 + 1) / 2) * w := by
  obtain ⟨c, hUnit, hMinor, hInverse⟩ := orthonormal_frame_has_controlled_coordinate_inverse Q hQ
  refine ⟨c, hUnit, hMinor, ?_⟩
  exact fresh_kernel_deformation_graph_budget_of_chart hn D I hI Z Q hQ hKernel Zoff c hInverse

theorem fresh_kernel_chart_uniform_graph_budget {w n : ℕ} (hn : n < w)
    (D : Matrix (Fin w) (Fin w) ℂ) (I : Finset (Fin w)) (hI : I.card = n)
    (Z : Matrix (Fin n) (Fin w) ℂ) (Q : Matrix (Fin w) (Fin (w - n)) ℂ)
    (hQ : Q.conjTranspose * Q = 1)
    (hKernel : (Z + D.submatrix (I.orderEmbOfFin hI) id) * Q = 0) :
    ∃ c : Fin (w - n) ↪o Fin w, IsUnit (Q.submatrix c id) ∧
      Real.exp (-(Real.log 2 / 2) * w) ≤ ‖(Q.submatrix c id).det‖ ∧
      ∀ Zoff : Matrix (Fin (w - n)) (Fin w) ℂ,
        graphLogVolume (freshKernelDeformation D I hI Q Zoff c) ≤
          graphLogVolume (whitenedComplement D I) +
            (∑ i, ∑ j, ‖Z i j‖ ^ 2) / 2 + (∑ i, ∑ j, ‖Zoff i j‖ ^ 2) / 2 +
            ((5 * Real.log 2 + 1) / 2) * w := by
  obtain ⟨c, hUnit, hMinor, hInverse⟩ := orthonormal_frame_has_controlled_coordinate_inverse Q hQ
  exact ⟨c, hUnit, hMinor, fun Zoff =>
    fresh_kernel_deformation_graph_budget_of_chart hn D I hI Z Q hQ hKernel Zoff c hInverse⟩

end PeriodicBands
