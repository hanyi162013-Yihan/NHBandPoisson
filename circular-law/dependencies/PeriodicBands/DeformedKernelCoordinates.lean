module

public import PeriodicBands.SparseSupportExtension
public import PeriodicBands.SparseImageExponential
public import PeriodicBands.ExponentialKernelThreshold

/-! # The explicit graph-volume kernel incompressibility consequence

The hypotheses are the already separated large-support-minor and noise
energy events. The conclusion applies simultaneously to every kernel unit
vector; its coordinate scale contains two deformation-volume terms.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem deformed_kernel_many_exponentially_large_coordinates {w : ℕ} (hw : 0 < w)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (Z D : Matrix (Fin w) (Fin w) ℂ)
    (hMinors : ∀ c : Fin (sparseMinorDimension w) ↪o Fin w,
      HasLargeRowMinor (δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w)) ((Z + D).submatrix id c))
    (hEnergy : (∑ i, ∑ j, ‖Z i j‖ ^ 2) ≤ L * w)
    (v : EuclideanSpace ℂ (Fin w)) (hv : ‖v‖ = 1)
    (hKer : Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) (Z + D) v = 0) :
    sparseMinorDimension w ≤ ((Finset.univ : Finset (Fin w)).filter (fun i =>
      Real.exp (-2 * graphLogVolume D - (|Real.log δ| + 8 + 3 * L / 2 + Real.log 2) * w) ≤ ‖v i‖)).card := by
  let C := |Real.log δ| + 3 + L / 2 + Real.log 2
  let γ := Real.exp (-graphLogVolume D - C * w)
  let M := (w : ℝ) * Real.exp (graphLogVolume D) + Real.sqrt (L * w)
  let T := Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) (Z + D)
  have hBounds := sparseMinorDimension_bounds hw
  have hSparse : SparseImageLowerBound T (sparseMinorDimension w) γ := by
    apply coordinate_inclusion_bounds_give_sparse_image_bound hBounds.2.1
    intro c x
    exact deformed_sparse_image_exponential hw hδ Z D c (hMinors c) hEnergy x
  have hT : ‖T‖ ≤ M := deformed_operator_le Z D hEnergy
  have hγ : 0 < γ := Real.exp_pos _
  have hM : 0 ≤ M := by positivity
  have hC : 0 ≤ C := by
    have hLog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp only [C]
    linarith [abs_nonneg (Real.log δ)]
  have hThreshold := exponential_kernel_threshold_strict (by exact_mod_cast hw : (1 : ℝ) ≤ w)
    (graphLogVolume_nonneg D) hC hL
  have hCost : C + L + 5 = |Real.log δ| + 8 + 3 * L / 2 + Real.log 2 := by dsimp only [C]; ring
  rw [hCost] at hThreshold
  exact kernel_unit_has_many_large_coordinates T hγ hM (Real.exp_pos _).le hSparse hT hThreshold v hv hKer

end PeriodicBands
