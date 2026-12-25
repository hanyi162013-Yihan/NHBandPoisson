module

public import PeriodicBands.ScalarBoundaryCompletionMoment
public import PeriodicBands.BoundaryGaussianGroupSampling

/-! # Each literal Gaussian boundary row is the normalized complex linear image of its actual row group -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def scalarLiftedColumn (w n : ℕ) : Fin (2 * w) ⊕ Fin n → Fin (2 * w + n)
  | Sum.inl i => Fin.castAdd n i
  | Sum.inr t => Fin.natAdd (2 * w) t

def scalarBoundaryRowSupport {w n m r : ℕ} (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (i : Fin (2 * w)) : Matrix (Fin (2 * w)) (Fin (2 * w + n)) ℂ :=
  match e i with
  | Sum.inl _ => scalarInitialRestriction w n
  | Sum.inr _ => scalarTerminalRestriction w n

def scalarBoundaryRowMap {w n m r : ℕ} (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (i : Fin (2 * w)) : (Fin (2 * w) → ℂ) →ₗ[ℂ] (Fin (2 * w) ⊕ Fin n → ℂ) :=
  ((((Real.sqrt ((2 * w : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) •
    Matrix.toLin' (((scalarBoundaryRowSupport (n := n) e i).submatrix id (scalarLiftedColumn w n)).transpose)

theorem scalar_boundary_row_map_apply {w n m r : ℕ}
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) (i : Fin (2 * w))
    (v : Fin (2 * w) → ℂ) (j : Fin (2 * w) ⊕ Fin n) :
    scalarBoundaryRowMap (n := n) e i v j =
      ∑ t, (((Real.sqrt ((2 * w : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * v t *
        scalarBoundaryRowSupport e i t (scalarLiftedColumn w n j) := by
  simp only [scalarBoundaryRowMap, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  ring

theorem original_unit_noise_entry_scale {m d : ℕ} (x : Fin m → Fin d → ℝ) (i : Fin m) (j : Fin d) :
    originalRectangularNoise (fun _ _ => 1) x i j =
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (x i j : ℂ) := by
  simp only [originalRectangularNoise, one_mul, Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv, Complex.ofReal_mul]
  ring

theorem scalar_boundary_normalized_row_action {w n m r : ℕ}
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (p : (Fin m → Fin (2 * w) → ℝ) × (Fin r → Fin (2 * w) → ℝ))
    (i : Fin (2 * w)) (j : Fin (2 * w + n)) :
    ((scalarSplitBoundary (n := n) (originalRectangularNoise (fun _ _ => 1) p.1)
      (originalRectangularNoise (fun _ _ => 1) p.2)).submatrix e id) i j =
      ∑ t, (((Real.sqrt ((2 * w : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (boundaryPanelRowReadout e p i t : ℂ) *
        scalarBoundaryRowSupport e i t j := by
  cases h : e i with
  | inl u =>
    simp [scalarSplitBoundary, scalarBoundaryRowSupport, boundaryPanelRowReadout, h,
      Matrix.mul_apply, original_unit_noise_entry_scale]
  | inr u =>
    simp [scalarSplitBoundary, scalarBoundaryRowSupport, boundaryPanelRowReadout, h,
      Matrix.mul_apply, original_unit_noise_entry_scale]

end PeriodicBands
