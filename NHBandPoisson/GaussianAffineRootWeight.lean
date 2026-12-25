module

public import NHBandPoisson.PencilDensityComparison
public import NHBandPoisson.RegressionMoments

/-! The first Kac–Rice weight of an affine Gaussian value and derivative
under a common rescaling of their means. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

theorem gaussianRowAction_atAction (a b : J → ℂ) (u : ℂ) (x : J → ℂ) :
    let k : ℂ := (∑ j, b j * conj (a j)) / ((∑ j, ‖a j‖ ^ 2 : ℝ) : ℂ)
    gaussianRowAction b (gaussianRowAtAction a u x) =
      gaussianRowAction (fun j ↦ b j - k * a j) x + k * u := by
  intro k
  let A : ℂ := ((∑ j, ‖a j‖ ^ 2 : ℝ) : ℂ)
  have ht (j : J) : b j * gaussianRowAtAction a u x j =
      (b j - k * a j) * x j + k * a j * x j -
      (b j * conj (a j) / A) * gaussianRowAction a x + (b j * conj (a j) / A) * u := by
    simp only [gaussianRowAtAction, gaussianRowResidual, gaussianRowLift, Pi.add_apply,
      Pi.sub_apply, A]
    ring
  unfold gaussianRowAction
  simp only [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  change _ + k * (∑ j, a j * x j) - k * (∑ j, a j * x j) + k * u = _
  rw [add_sub_cancel_right]

private theorem lintegral_norm_sq_gaussianRowAffine (σ : ℝ≥0) (b : J → ℂ) (n : ℂ) :
    (∫⁻ x, ENNReal.ofReal (‖gaussianRowAction b x + n‖ ^ 2)
      ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) =
      ENNReal.ofReal (2 * (σ : ℝ) * (∑ j, ‖b j‖ ^ 2) + ‖n‖ ^ 2) := by
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let f (x : J → ℂ) := gaussianRowAction b x + n
  have hI : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (memLp_two_gaussianRowAffine σ b n).aestronglyMeasurable).mp
      (memLp_two_gaussianRowAffine σ b n)
  have hC : Integrable (fun x ↦ f x * conj (f x)) μ :=
    integrable_gaussianRowAffine_mul_conj σ b b n n
  change (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg ‖f x‖)]
  congr 1
  have hFix (x : J → ℂ) : ‖f x‖ ^ 2 = RCLike.re (f x * conj (f x)) := by
    rw [Complex.mul_conj, ← Complex.sq_norm]
    rfl
  simp_rw [hFix]
  rw [integral_re hC]
  change Complex.re (∫ x, (gaussianRowAction b x + n) *
    conj (gaussianRowAction b x + n) ∂μ) = _
  rw [integral_gaussianRowAffine_mul_conj, sum_mul_conj_eq_norm_sq, Complex.mul_conj,
    ← Complex.sq_norm, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]

/-- Density at zero times the conditional squared norm of the derivative.
The two input means are `c * m` and `c * n`. -/
noncomputable def gaussianAffineRootWeight (σ : ℝ≥0) (a b : J → ℂ) (m n c : ℂ) : ℝ≥0∞ :=
  circularGaussianDensity (gaussianRowActionVariance σ a) (-(c * m)) *
    ∫⁻ x, ENNReal.ofReal
      (‖gaussianRowAction b (gaussianRowAtAction a (-(c * m)) x) + c * n‖ ^ 2)
      ∂Measure.pi (fun _ : J ↦ circularGaussian σ)

/-- The conditional Gaussian squared derivative gives a nonnegative affine
factor in `‖c‖²`, multiplied by the Gaussian density at the prescribed value. -/
theorem gaussianAffineRootWeight_form {σ : ℝ≥0} (hσ : 0 < σ)
    (a b : J → ℂ) (ha : ∃ j, a j ≠ 0) (m n : ℂ) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ ∀ c : ℂ,
      gaussianAffineRootWeight σ a b m n c =
        ENNReal.ofReal ((α + ‖c‖ ^ 2 * β) * Real.exp (-(‖c‖ ^ 2 * γ))) := by
  let v : ℝ≥0 := gaussianRowActionVariance σ a
  let k : ℂ := (∑ j, b j * conj (a j)) / ((∑ j, ‖a j‖ ^ 2 : ℝ) : ℂ)
  let d (j : J) := b j - k * a j
  let A : ℝ := 2 * (σ : ℝ) * (∑ j, ‖d j‖ ^ 2)
  let B : ℝ := ‖n - k * m‖ ^ 2
  let H : ℝ := (2 * Real.pi * (v : ℝ))⁻¹
  let G : ℝ := ‖m‖ ^ 2 / (2 * (v : ℝ))
  have hv : 0 < v := gaussianRowActionVariance_pos hσ ha
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := sq_nonneg _
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨H * A, H * B, G, mul_nonneg hH hA, mul_nonneg hH hB, by unfold G; positivity, ?_⟩
  intro c
  have hPoint (x : J → ℂ) :
      gaussianRowAction b (gaussianRowAtAction a (-(c * m)) x) + c * n =
        gaussianRowAction d x + c * (n - k * m) := by
    rw [gaussianRowAction_atAction]
    change gaussianRowAction d x + k * (-(c * m)) + c * n = _
    ring
  have hInt :
      (∫⁻ x, ENNReal.ofReal (‖gaussianRowAction d x + c * (n - k * m)‖ ^ 2)
          ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) =
        ENNReal.ofReal (A + ‖c‖ ^ 2 * B) := by
    rw [lintegral_norm_sq_gaussianRowAffine, norm_mul, mul_pow]
  unfold gaussianAffineRootWeight
  simp_rw [hPoint]
  rw [hInt, circularGaussianDensity_eq_radial hv,
    ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [norm_neg, norm_mul, mul_pow]
  change H * Real.exp (-(‖c‖ ^ 2 * ‖m‖ ^ 2) / (2 * (v : ℝ))) *
    (A + ‖c‖ ^ 2 * B) = _
  rw [show -(‖c‖ ^ 2 * ‖m‖ ^ 2) / (2 * (v : ℝ)) = -(‖c‖ ^ 2 * G) by
    unfold G; ring]
  ring

theorem half_physical_gaussianAffineRootWeight_le {σ : ℝ≥0} (hσ : 0 < σ)
    (a b : J → ℂ) (ha : ∃ j, a j ≠ 0) (m n c : ℂ)
    (hc₀ : 1/2 ≤ ‖c‖ ^ 2) (hc₁ : ‖c‖ ^ 2 ≤ 1) :
    (1/2 : ℝ≥0∞) * gaussianAffineRootWeight σ a b m n 1 ≤
      gaussianAffineRootWeight σ a b m n c := by
  obtain ⟨α, β, γ, hα, hβ, hγ, h⟩ := gaussianAffineRootWeight_form hσ a b ha m n
  rw [h 1, h c, norm_one, one_pow, one_mul, one_mul,
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_mul (by norm_num)]
  have he : -(‖c‖ ^ 2 * γ) = -‖c‖ ^ 2 * γ := by ring
  rw [he]
  exact ENNReal.ofReal_le_ofReal (half_physical_pencilDensity_le hα hβ hγ hc₀ hc₁)

end NHBandPoisson
