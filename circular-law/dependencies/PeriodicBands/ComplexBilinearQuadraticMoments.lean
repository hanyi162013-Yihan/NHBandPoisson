module

public import PeriodicBands.ComplexQuadraticMomentMatching

/-! # Real-linear and bilinear Taylor data have exactly matched expectations under the covariance-matching Gaussian -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def complexBilinearQuadratic (c : ℝ) (A : ℂ →ₗ[ℝ] ℝ) (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) (z : ℂ) : ℝ :=
  c + A z + B z z / 2

theorem complex_bilinear_quadratic_real_scale (c : ℝ) (A : ℂ →ₗ[ℝ] ℝ)
    (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) (r : ℝ) (z : ℂ) :
    complexBilinearQuadratic c A B (r • z) =
      complexBilinearQuadratic c (r • A) (r ^ 2 • B) z := by
  simp only [complexBilinearQuadratic, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem complex_bilinear_quadratic_coordinate_expansion (c : ℝ)
    (A : ℂ →ₗ[ℝ] ℝ) (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    complexBilinearQuadratic c A B z =
      complexRealQuadratic c (A 1) (A Complex.I) (B 1 1 / 2)
        ((B 1 Complex.I + B Complex.I 1) / 2) (B Complex.I Complex.I / 2) z := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  have hA : A z = z.re * A 1 + z.im * A Complex.I := by
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul]
  have hB : B z z = z.re ^ 2 * B 1 1 + z.re * z.im * B 1 Complex.I +
      z.re * z.im * B Complex.I 1 + z.im ^ 2 * B Complex.I Complex.I := by
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  unfold complexBilinearQuadratic complexRealQuadratic
  rw [hA, hB]
  ring

theorem complex_bilinear_quadratic_integrable (L : CenteredUnitLaw) (c : ℝ)
    (A : ℂ →ₗ[ℝ] ℝ) (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) :
    Integrable (complexBilinearQuadratic c A B) L.law := by
  change Integrable (fun z => complexBilinearQuadratic c A B z) L.law
  simp_rw [complex_bilinear_quadratic_coordinate_expansion]
  exact complex_real_quadratic_integrable L _ _ _ _ _ _

theorem complex_bilinear_quadratic_moment_matching (L G : CenteredUnitLaw)
    (hSecond : complexEntrySecondMoment L = complexEntrySecondMoment G) (c : ℝ)
    (A : ℂ →ₗ[ℝ] ℝ) (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) :
    (∫ z, complexBilinearQuadratic c A B z ∂L.law) =
      ∫ z, complexBilinearQuadratic c A B z ∂G.law := by
  simp_rw [complex_bilinear_quadratic_coordinate_expansion]
  exact complex_real_quadratic_moment_matching L G hSecond _ _ _ _ _ _

theorem matching_complex_gaussian_bilinear_quadratic_expectation (L : CenteredUnitLaw) (c : ℝ)
    (A : ℂ →ₗ[ℝ] ℝ) (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) :
    (∫ z, complexBilinearQuadratic c A B z ∂L.law) =
      ∫ z, complexBilinearQuadratic c A B z ∂(matchingComplexGaussianLaw L).law :=
  complex_bilinear_quadratic_moment_matching L (matchingComplexGaussianLaw L)
    (matching_complex_gaussian_second_moment L).symm c A B

end PeriodicBands
