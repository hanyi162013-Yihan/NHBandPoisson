module

public import PeriodicBands.ColumnChartCoordinates

/-! # A small quotient image confines the selected coordinates to small disks -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def columnChartOutsideCenter {r k : ℕ} (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k)
    (w : Fin k → ℂ) (v : Fin r → ℂ) (i : Fin r) : ℂ :=
  -(∑ j : {j // j ∉ Set.range c}, maximalColumnChart P c i j * w j) -
    ((P.submatrix id c)⁻¹ *ᵥ v) i

theorem columnChartSmallProjection_confines_coordinates {r k : ℕ} (hk : 0 < k)
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k) (hc : Function.Injective c)
    (hDet : (P.submatrix id c).det ≠ 0) (hInv : ‖(P.submatrix id c)⁻¹‖ ≤ k)
    (w : Fin k → ℂ) (v : Fin r → ℂ) {δ : ℝ}
    (hSmall : ‖WithLp.toLp 2 (P *ᵥ w + v)‖ < δ / k) (i : Fin r) :
    ‖w (c i) - columnChartOutsideCenter P c w v i‖ < δ := by
  let y := WithLp.toLp 2 (P *ᵥ w + v)
  let A := (P.submatrix id c)⁻¹
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
  have hOp := A.l2_opNorm_mulVec y
  have hCoord := PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ (P *ᵥ w + v))) i
  have hBound : ‖(A *ᵥ (P *ᵥ w + v)) i‖ < δ := by
    calc
      _ ≤ ‖WithLp.toLp 2 (A *ᵥ (P *ᵥ w + v))‖ := hCoord
      _ ≤ ‖A‖ * ‖y‖ := hOp
      _ ≤ (k : ℝ) * ‖y‖ := mul_le_mul_of_nonneg_right hInv (norm_nonneg _)
      _ < (k : ℝ) * (δ / k) := mul_lt_mul_of_pos_left hSmall hkReal
      _ = δ := by field_simp
  have hIdentity : (A *ᵥ (P *ᵥ w + v)) i = w (c i) - columnChartOutsideCenter P c w v i := by
    rw [maximalColumnChart_affine_coordinate P c hc hDet]
    dsimp only [columnChartOutsideCenter]
    ring
  rwa [hIdentity] at hBound

end PeriodicBands
