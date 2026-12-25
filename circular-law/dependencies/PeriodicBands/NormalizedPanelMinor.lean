module

public import PeriodicBands.OriginalRectangularMinorMoment
public import PeriodicBands.OriginalRectangularNoise

/-! # The physical boundary minor is the literal normalized original panel minor -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2600000

def originalNormalizedPanelMinor {m d : ℕ} (x : Fin m → Fin d → ℝ) (I : Set.powersetCard (Fin d) m) : ℂ :=
  Matrix.det ((originalRectangularNoise (fun _ _ => 1) x).submatrix id (Set.powersetCard.ofFinEmbEquiv.symm I))

theorem original_normalized_panel_minor_scale {m d : ℕ} (x : Fin m → Fin d → ℝ) (I : Set.powersetCard (Fin d) m) :
    originalNormalizedPanelMinor x I = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) ^ m * originalRawPanelMinor x I := by
  let c : ℂ := (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)
  let R : Matrix (Fin m) (Fin m) ℂ := fun i j => (x i (Set.powersetCard.ofFinEmbEquiv.symm I j) : ℂ)
  have hMatrix : (originalRectangularNoise (fun _ : Fin m => fun _ : Fin d => 1) x).submatrix id
      (Set.powersetCard.ofFinEmbEquiv.symm I) = c • R := by
    ext i j
    change (((1 * x i (Set.powersetCard.ofFinEmbEquiv.symm I j) / Real.sqrt (d : ℝ) : ℝ) : ℂ)) = c * R i j
    simp only [one_mul, c, R, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_mul, div_eq_mul_inv]
    ring

  change Matrix.det ((originalRectangularNoise (fun _ _ => 1) x).submatrix id
    (Set.powersetCard.ofFinEmbEquiv.symm I)) = c ^ m * R.det
  rw [hMatrix, Matrix.det_smul, Fintype.card_fin]

theorem normalized_panel_minor_scale_norm_sq {m d : ℕ} :
    ‖(((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) ^ m‖ ^ 2 = (d : ℝ)⁻¹ ^ m := by
  rw [norm_pow, pow_right_comm]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

end PeriodicBands
