module

public import NHBandPoisson.OpenKernelDensityRegression
public import NHBandPoisson.GaussianRowScale

/-! Restore the unnormalized Gaussian action in the open kernel density. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Product of the densities of the retained row equations in the original
complex action coordinates. -/
noncomputable def openKernelRawActionDensity (z : ℂ) (i : Site W ℓ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ∏ r : DeletedSite i, circularGaussianDensity
    (gaussianRowActionVariance ((6 * (W : ℝ≥0))⁻¹) (fun j : OpenKernelActive r.val ↦ v j.val))
    (z * v r.val)

theorem openKernelActionDensity_normalized_eq_raw (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) (hx : ∀ r, x r ≠ 0) :
    ENNReal.ofReal ((∏ r, ‖x r‖ ^ 2)⁻¹) * openKernelActionDensity z i x =
      openKernelRawActionDensity z i (fixedKernelPinnedVector i x) := by
  let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  unfold openKernelActionDensity openKernelRawActionDensity
  rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg
    (fun r _ ↦ inv_nonneg.mpr (sq_nonneg ‖x r‖)), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  let a (j : OpenKernelActive r.val) := fixedKernelPinnedVector i x j.val
  have ha : ∃ j, a j ≠ 0 := ⟨openKernelDiagonalLabel r.val, by
    change fixedKernelPinnedVector i x r.val ≠ 0
    rw [fixedKernelPinnedVector_retained]
    exact hx r⟩
  have h := circularGaussianDensity_normalized_row hσ a ha (hx r) z
  change ENNReal.ofReal ((‖x r‖ ^ 2)⁻¹) * circularGaussianDensity
    (gaussianRowActionVariance σ (fun j ↦ a j / x r)) z =
      circularGaussianDensity (gaussianRowActionVariance σ a) (z * fixedKernelPinnedVector i x r.val)
  rw [fixedKernelPinnedVector_retained, mul_comm z]
  exact h

theorem openKernelRegressionWeight_eq_raw (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    (H : BandMatrix W ℓ × (DeletedSite i → ℂ) → ℝ≥0∞)
    (x : DeletedSite i → ℂ) (hx : ∀ r, x r ≠ 0) :
    openKernelRegressionWeight z i H x =
      openKernelRawActionDensity z i (fixedKernelPinnedVector i x) *
        ∫⁻ t, (∫⁻ y, openKernelDeterminantMark z i H x
          (assembleOpenKernelRows i (openKernelRegressedRows z i x y) t)
          ∂Measure.pi (fun r : DeletedSite i ↦ Measure.pi (fun _ : OpenKernelActive r.val ↦ entryLaw W)))
          ∂Measure.pi (fun _ : OpenKernelActive i ↦ entryLaw W) := by
  unfold openKernelRegressionWeight
  rw [openKernelActionDensity_normalized_eq_raw hW z i x hx]

end NHBandPoisson
