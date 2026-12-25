module

public import PeriodicBands.ComplexPivotFreshNoiseDecomposition
public import PeriodicBands.AmbientBlockNormalization

/-! # Exact ambient normalization for complex fresh-square weights -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def complexAmbientSquareWeights (M w : ℕ) (θ : Fin w → Fin w → ℂ) : Fin w → Fin w → ℂ :=
  fun i j => θ i j * (Real.sqrt ((w : ℝ) / M) : ℂ)

def ambientComplexSquareNoise {w : ℕ} (M : ℕ) (θ x : Fin w → Fin w → ℂ) :
    Matrix (Fin w) (Fin w) ℂ := fun i j => θ i j * x i j / (Real.sqrt M : ℂ)

theorem complex_noise_ambient_normalization {w M : ℕ} (hw : 0 < w) (hM : 0 < M)
    (θ x : Fin w → Fin w → ℂ) :
    complexRectangularNoise (complexAmbientSquareWeights M w θ) x = ambientComplexSquareNoise M θ x := by
  ext i j
  change (θ i j * (freshVarianceRatio M w : ℂ)) * x i j / (Real.sqrt w : ℂ) = _
  rw [mul_comm (θ i j) (freshVarianceRatio M w : ℂ)]
  exact complex_fresh_weight_rescaling_entry hM hw (θ i j) (x i j)

theorem complex_ambient_square_weight_bounds {R w M : ℕ} (hR : 0 < R) (hw : 0 < w) (hM : 0 < M)
    (hwM : w ≤ M) (hAspect : M ≤ R * w) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    (θ : Fin w → Fin w → ℂ) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) :
    ∀ i j, ‖complexAmbientSquareWeights M w θ i j‖ ∈ Set.Icc (ell / Real.sqrt (R : ℝ)) L := by
  have h := ambient_square_weight_bounds hR hw hM hwM hAspect hell hL (fun i j => ‖θ i j‖) hθ
  intro i j
  simpa only [complexAmbientSquareWeights, ambientSquareWeights, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using h i j

end PeriodicBands
