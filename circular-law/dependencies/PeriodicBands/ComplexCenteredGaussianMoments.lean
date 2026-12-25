module

public import PeriodicBands.ComplexQuadraticMomentMatching
public import PeriodicBands.StandardGaussianComplexMoments
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Affine moments and odd-moment cancellation for arbitrary centered complex Gaussian entries -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped ENNReal ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem complex_gaussian_affine_memLp (L : CenteredUnitLaw) [IsGaussian L.law]
    (b c : ℂ) (p : ℕ) : MemLp (fun u : ℂ => b + c * u) (p : ℝ≥0∞) L.law := by
  exact (memLp_const b).add ((IsGaussian.memLp_id L.law (p : ℝ≥0∞) (by simp)).const_mul c)

theorem complex_gaussian_affine_norm_power_integrable (L : CenteredUnitLaw) [IsGaussian L.law]
    (b c : ℂ) (p : ℕ) : Integrable (fun u : ℂ => ‖b + c * u‖ ^ p) L.law :=
  (complex_gaussian_affine_memLp L b c p).integrable_norm_pow'

theorem complex_gaussian_affine_mixed_integrable (L : CenteredUnitLaw) [IsGaussian L.law]
    (b c : ℂ) (a d : ℕ) :
    Integrable (fun u : ℂ => (b + c * u) ^ a * conj (b + c * u) ^ d) L.law := by
  apply (complex_gaussian_affine_norm_power_integrable L b c (a + d)).mono' (by fun_prop)
  filter_upwards [] with u
  simp only [norm_mul, norm_pow, Complex.norm_conj, pow_add, le_refl]

theorem complex_gaussian_affine_mixed_norm_bound (L : CenteredUnitLaw) [IsGaussian L.law]
    (b c : ℂ) (a d : ℕ) :
    ‖∫ u : ℂ, (b + c * u) ^ a * conj (b + c * u) ^ d ∂L.law‖ ≤
      ∫ u : ℂ, ‖b + c * u‖ ^ (a + d) ∂L.law := by
  simpa only [norm_mul, norm_pow, Complex.norm_conj, pow_add] using
    norm_integral_le_integral_norm (μ := L.law)
      (fun u : ℂ => (b + c * u) ^ a * conj (b + c * u) ^ d)

theorem complex_centered_gaussian_map_neg (L : CenteredUnitLaw) [IsGaussian L.law] :
    Measure.map (fun z : ℂ => -z) L.law = L.law := by
  change Measure.map (-(ContinuousLinearMap.id ℝ ℂ)) L.law = L.law
  apply Measure.ext_of_charFunDual
  funext A
  rw [charFunDual_map, IsGaussian.charFunDual_eq_of_integral_eq_zero L.centered,
    IsGaussian.charFunDual_eq_of_integral_eq_zero L.centered]
  have hA : A.comp (-(ContinuousLinearMap.id ℝ ℂ)) = -A := by ext z; simp
  rw [hA]
  have hv : Var[⇑(-A); L.law] = Var[⇑A; L.law] := by
    change Var[fun z => -(A z); L.law] = _
    exact variance_fun_neg
  rw [hv]

theorem complex_gaussian_third_mixed_zero (L : CenteredUnitLaw) [IsGaussian L.law]
    (a d : ℕ) (had : a + d = 3) :
    (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0 := by
  have hi : Integrable (fun u : ℂ => u ^ a * conj u ^ d) L.law := by
    simpa only [zero_add, one_mul] using complex_gaussian_affine_mixed_integrable L 0 1 a d
  have hNeg := integral_map (μ := L.law) (φ := fun z : ℂ => -z)
    (f := fun u : ℂ => u ^ a * conj u ^ d) (by fun_prop) (by fun_prop)
  rw [complex_centered_gaussian_map_neg L] at hNeg
  have hPoint (u : ℂ) : (-u) ^ a * conj (-u) ^ d = -(u ^ a * conj u ^ d) := by
    rw [map_neg, neg_pow, neg_pow]
    calc
      _ = (-1 : ℂ) ^ (a + d) * (u ^ a * conj u ^ d) := by rw [pow_add]; ring
      _ = _ := by rw [had]; norm_num
  simp_rw [hPoint] at hNeg
  rw [integral_neg] at hNeg
  have hTwo : (2 : ℂ) * (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0 := by
    linear_combination hNeg
  exact (mul_eq_zero.mp hTwo).resolve_left (by norm_num)

theorem complex_gaussian_real_linear_fourth (L : CenteredUnitLaw) [IsGaussian L.law]
    (A : ℂ →L[ℝ] ℝ) :
    (∫ z : ℂ, (A z) ^ 4 ∂L.law) = 3 * (∫ z : ℂ, (A z) ^ 2 ∂L.law) ^ 2 := by
  have hMean : (∫ z : ℂ, A z ∂L.law) = 0 := by
    rw [IsGaussian.integral_dual, L.centered, map_zero]
  have hVar : Var[A; L.law] = ∫ z : ℂ, (A z) ^ 2 ∂L.law := by
    rw [variance_eq_integral (by fun_prop), hMean]
    simp only [sub_zero]
  calc
    _ = ∫ x : ℝ, x ^ 4 ∂Measure.map A L.law :=
      (integral_map (by fun_prop) (by fun_prop)).symm
    _ = 3 * ((Var[A; L.law]).toNNReal : ℝ) ^ 2 := by
      rw [IsGaussian.map_eq_gaussianReal, hMean, gaussianReal_centered_fourthMoment]
    _ = _ := by rw [Real.coe_toNNReal _ (variance_nonneg _ _), hVar]

end PeriodicBands
