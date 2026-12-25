module

public import NHBandPoisson.PoissonProbeGaussianLog

/-! Eliminate the multiple of the value vector in the quotient rule.
The resulting affine action is the conditional derivative at the test point. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

def probeDerivativeResidual (a b : J → ℂ) (j : J) :=
  b j - probeRowProjection a b * a j

def probeDerivativeOffset (a b : J → ℂ) (u : ℂ) := probeRowProjection a b * u - 1

theorem probeDerivativeResidual_eq (a b : J → ℂ) (u : ℂ) (x : J → ℂ) :
    gaussianRowAction (probeDerivativeResidual a b) x + probeDerivativeOffset a b u =
      gaussianRowAction b (gaussianRowAtAction a u x) - 1 := by
  rw [gaussianRowAction_atAction,probeDerivativeOffset,← add_sub_assoc]
  rfl

theorem probeDerivativeResidual_sub (a b : J → ℂ) (u : ℂ) (x : J → ℂ) :
    gaussianRowAction (probeDerivativeResidual a b) x + probeDerivativeOffset a b u =
      gaussianRowAction b x - 1 - probeRowProjection a b * (gaussianRowAction a x - u) := by
  rw [probeDerivativeResidual_eq,probeRowAction_regression]
  ring

private theorem probeQuotient_clear (x y g h k : ℂ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    probeDerivativeRatio (x / (r:ℂ)) (y / (r:ℂ))
      ((g - k*x) / ((t*r:ℝ):ℂ)) ((h-k*y) / ((t*r:ℝ):ℂ)) =
      (g*y - x*h) / y ^ 2 / (t:ℂ) := by
  by_cases hy : y = 0
  · simp [hy,probeDerivativeRatio]
  rw [probeDerivativeRatio,Complex.ofReal_mul]
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring

theorem probeTransverseRatio_eq (a b : J → ℂ) (u : ℂ) (x y : J → ℂ)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    probeTransverseRatio a (probeDerivativeResidual a b) u (probeDerivativeOffset a b u) r (t*r) x y =
      ((gaussianRowAction b x - 1) * (gaussianRowAction a y - u) -
        (gaussianRowAction a x - u) * (gaussianRowAction b y - 1)) /
        (gaussianRowAction a y - u) ^ 2 / (t:ℂ) := by
  simp only [probeTransverseRatio,probeNormalizedForm,probeDerivativeResidual_sub,← sub_eq_add_neg]
  exact probeQuotient_clear _ _ _ _ _ hr ht

/-- The Gaussian conditional expectation of the normalized derivative
appearing in the first inequality in (7.3). -/
def probeMarkedDerivativeMean (σ : ℝ≥0) (a b : J → ℂ) (u : ℂ) :=
  probeGaussianPinWeight σ a u * ∫ x,
    ‖gaussianRowAction b (gaussianRowAtAction a u x) - 1‖ / probeGaussianScale σ a
      ∂probeGaussianLaw J σ

theorem probeMarkedDerivativeMean_nonneg (σ : ℝ≥0) (a b : J → ℂ) (u : ℂ) :
    0 ≤ probeMarkedDerivativeMean σ a b u :=
  mul_nonneg (probeGaussianPinWeight_pos _ _ _).le
    (integral_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (probeGaussianScale_nonneg _ _))

theorem probeMarkedDerivativeMean_eq (σ : ℝ≥0) (a b : J → ℂ) (u : ℂ) (t : ℝ) :
    probeMarkedDerivativeMean σ a b u / t =
      probeGaussianPinWeight σ a u *
        (probeAffineMean σ (probeDerivativeResidual a b) (probeDerivativeOffset a b u) /
          (t * probeGaussianScale σ a)) := by
  simp only [probeMarkedDerivativeMean,probeAffineMean,probeDerivativeResidual_eq,integral_div]
  ring

end NHBandPoisson

