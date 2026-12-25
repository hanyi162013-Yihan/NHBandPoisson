module

public import PeriodicBands.GaussianAffineRelativeSmallBall

/-! # A nonzero affine Gaussian image is nonzero almost surely under its actual input law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussian_affine_nonzero_ae (B : EuclideanSpace ℝ ι →L[ℝ] E)
    (u : E) (hNonzero : u ≠ 0 ∨ B ≠ 0) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ ι), u + B x ≠ 0 := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  let C := 16 + Real.exp 1
  let E₀ := {x : EuclideanSpace ℝ ι | u + B x = 0}
  have hC : 0 < C := by dsimp only [C]; positivity
  have hM : 0 ≤ gaussianAffineScale B u := (gaussian_affine_scale_positive_iff B u).mpr hNonzero |>.le
  have hZero : μ.real E₀ = 0 := by
    by_contra h
    have hp : 0 < μ.real E₀ := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
    let δ := μ.real E₀ / (2 * C)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hSub : E₀ ⊆ {x : EuclideanSpace ℝ ι | ‖u + B x‖ ≤ gaussianAffineScale B u * δ ^ 2} := by
      intro x hx
      change u + B x = 0 at hx
      change ‖u + B x‖ ≤ _
      rw [hx, norm_zero]
      positivity
    have hMono := measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub
    have hBall := gaussian_affine_relative_power_smallBall B u hNonzero hδ
    have hLe : μ.real E₀ ≤ C * δ := hMono.trans hBall
    have hVal : C * δ = μ.real E₀ / 2 := by dsimp only [δ]; field_simp
    rw [hVal] at hLe
    linarith
  have hMeasure : μ E₀ = 0 := (measureReal_eq_zero_iff (μ := μ) (s := E₀)).mp hZero
  rw [ae_iff]
  simpa only [not_not] using hMeasure

end PeriodicBands
