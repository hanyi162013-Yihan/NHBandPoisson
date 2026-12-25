module

public import PeriodicBands.PaddedHistoryMatrix
public import PeriodicBands.PastRowMask

/-! # A common normal-coordinate threshold for every good past history

The deformation is always charged against the original full matrix D.
Zeroing its unrevealed rows costs only one additional w in the exponent.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def pastNormalThreshold {w : ℕ} (δ L : ℝ) (D : Matrix (Fin w) (Fin w) ℂ) : ℝ :=
  Real.exp (-2 * graphLogVolume D - (|Real.log δ| + 9 + 3 * L / 2 + Real.log 2) * w)

theorem pastNormalThreshold_pos {w : ℕ} (δ L : ℝ) (D : Matrix (Fin w) (Fin w) ℂ) :
    0 < pastNormalThreshold δ L D := Real.exp_pos _

theorem good_past_history_has_large_normal {Ω : Type*} {w n : ℕ} (hw : 0 < w) (hn : n < w)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (x : Fin n → Ω)
    (Z D : Matrix (Fin w) (Fin w) ℂ)
    (hRows : paddedHistoryMatrix row n x = Z + pastRowMask n D)
    (hMinors : ∀ c : Fin (sparseMinorDimension w) ↪o Fin w,
      HasLargeRowMinor (δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w))
        ((paddedHistoryMatrix row n x).submatrix id c))
    (hEnergy : (∑ i, ∑ j, ‖Z i j‖ ^ 2) ≤ L * w) :
    LargeCoordinateNormal (1 - chronologicalProjection row n x)
      (pastNormalThreshold δ L D) (sparseMinorDimension w) := by
  classical
  apply padded_history_kernel_bound_gives_normal row x hn
  intro u hu hKer
  have hKer' : Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) (Z + pastRowMask n D) u = 0 := by
    rw [← hRows]
    ext i
    exact congrFun hKer i
  have hMinor' : ∀ c : Fin (sparseMinorDimension w) ↪o Fin w,
      HasLargeRowMinor (δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w))
        ((Z + pastRowMask n D).submatrix id c) := by
    simpa only [← hRows] using hMinors
  have hCount := deformed_kernel_many_exponentially_large_coordinates hw hδ hL Z
    (pastRowMask n D) hMinor' hEnergy u hu hKer'
  apply hCount.trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hLarge⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi, ?_⟩
  apply le_trans ?_ hLarge
  apply Real.exp_le_exp.mpr
  have hVolume := pastRowMask_graphLogVolume_le n D
  nlinarith

end PeriodicBands
