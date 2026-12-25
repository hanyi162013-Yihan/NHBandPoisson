module

public import PeriodicBands.DeformedGraphBudget
public import PeriodicBands.SparseMinorDimension

/-! # The sparse image lower bound has one copy of the deformation volume -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem sparse_minor_coefficient_exponential_lower {δ w S L : ℝ} (hδ : 0 < δ) (hw : 1 ≤ w)
    {k : ℕ} (hk : 0 < k) (hkw : (k : ℝ) ≤ w) (hLog : (k : ℝ) * Real.log w ≤ w) :
    Real.exp (-S - (|Real.log δ| + 3 + L / 2 + Real.log 2) * w) ≤
      (δ / ((k : ℝ) * Real.sqrt w)) ^ k /
        ((k : ℝ) * Real.exp (S + L * w / 2 + w * Real.log 2)) := by
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  have hNumerator := sparse_minor_power_exponential_cutoff hδ hw hk hkw hLog
  have hKExp : (k : ℝ) ≤ Real.exp w := by have h := Real.add_one_le_exp w; linarith
  have hDen : (k : ℝ) * Real.exp (S + L * w / 2 + w * Real.log 2) ≤
      Real.exp (S + (L / 2 + Real.log 2 + 1) * w) := by
    apply (mul_le_mul_of_nonneg_right hKExp (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  apply (le_div_iff₀ (mul_pos hkReal (Real.exp_pos _))).mpr
  calc
    _ ≤ Real.exp (-S - (|Real.log δ| + 3 + L / 2 + Real.log 2) * w) *
        Real.exp (S + (L / 2 + Real.log 2 + 1) * w) :=
      mul_le_mul_of_nonneg_left hDen (Real.exp_pos _).le
    _ = Real.exp (-((|Real.log δ| + 2) * w)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := hNumerator

theorem deformed_sparse_image_exponential {w : ℕ} (hw : 0 < w) {δ L : ℝ} (hδ : 0 < δ)
    (Z D : Matrix (Fin w) (Fin w) ℂ)
    (c : Fin (sparseMinorDimension w) ↪o Fin w)
    (hMinor : HasLargeRowMinor (δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w))
      ((Z + D).submatrix id c))
    (hEnergy : (∑ i, ∑ j, ‖Z i j‖ ^ 2) ≤ L * w)
    (x : EuclideanSpace ℂ (Fin (sparseMinorDimension w))) :
    Real.exp (-graphLogVolume D - (|Real.log δ| + 3 + L / 2 + Real.log 2) * w) * ‖x‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin w) (𝕜 := ℂ) (Z + D) (extendCoordinates c.toEmbedding x)‖ := by
  have hBounds := sparseMinorDimension_bounds hw
  have hCoefficient := sparse_minor_coefficient_exponential_lower (S := graphLogVolume D) (L := L) hδ
    (by exact_mod_cast hw) hBounds.1 (by exact_mod_cast hBounds.2.1) hBounds.2.2
  have hτ : 0 ≤ δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w) := by positivity
  exact (mul_le_mul_of_nonneg_right hCoefficient (norm_nonneg x)).trans
    (deformed_sparse_lower_image hBounds.1 Z D c hτ hMinor hEnergy x)

end PeriodicBands
