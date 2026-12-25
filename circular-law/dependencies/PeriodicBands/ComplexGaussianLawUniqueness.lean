module

public import PeriodicBands.ComplexCenteredGaussianMoments
public import PeriodicBands.ComplexGaussianTripleSampling

/-! # A centered unit complex Gaussian law is determined by its complex second moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem complex_real_linear_coordinate_expansion (A : ℂ →L[ℝ] ℝ) (z : ℂ) :
    A z = z.re * A 1 + z.im * A Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]

theorem complex_real_linear_second_moment_matching (L G : CenteredUnitLaw)
    (hSecond : complexEntrySecondMoment L = complexEntrySecondMoment G)
    (A : ℂ →L[ℝ] ℝ) :
    (∫ z : ℂ, (A z) ^ 2 ∂L.law) = ∫ z : ℂ, (A z) ^ 2 ∂G.law := by
  have hPoint (z : ℂ) : (A z) ^ 2 =
      complexRealQuadratic 0 0 0 (A 1 ^ 2) (2 * A 1 * A Complex.I)
        (A Complex.I ^ 2) z := by
    rw [complex_real_linear_coordinate_expansion]
    unfold complexRealQuadratic
    ring
  calc
    _ = ∫ z, complexRealQuadratic 0 0 0 (A 1 ^ 2) (2 * A 1 * A Complex.I)
        (A Complex.I ^ 2) z ∂L.law := integral_congr_ae (Filter.Eventually.of_forall hPoint)
    _ = ∫ z, complexRealQuadratic 0 0 0 (A 1 ^ 2) (2 * A 1 * A Complex.I)
        (A Complex.I ^ 2) z ∂G.law :=
      complex_real_quadratic_moment_matching L G hSecond _ _ _ _ _ _
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun z => (hPoint z).symm))

theorem complex_gaussian_law_eq_of_second_moment (L G : CenteredUnitLaw)
    [IsGaussian L.law] [IsGaussian G.law]
    (hSecond : complexEntrySecondMoment L = complexEntrySecondMoment G) :
    L.law = G.law := by
  apply Measure.ext_of_charFunDual
  funext A
  rw [IsGaussian.charFunDual_eq_of_integral_eq_zero L.centered,
    IsGaussian.charFunDual_eq_of_integral_eq_zero G.centered]
  have hMeanL : (∫ z : ℂ, A z ∂L.law) = 0 := by
    rw [IsGaussian.integral_dual, L.centered, map_zero]
  have hMeanG : (∫ z : ℂ, A z ∂G.law) = 0 := by
    rw [IsGaussian.integral_dual, G.centered, map_zero]
  have hVar : Var[A; L.law] = Var[A; G.law] := by
    rw [variance_eq_integral (by fun_prop), variance_eq_integral (by fun_prop),
      hMeanL, hMeanG]
    simp only [sub_zero]
    exact complex_real_linear_second_moment_matching L G hSecond A
  rw [hVar]

theorem matching_complex_gaussian_law_eq_self (L : CenteredUnitLaw) [IsGaussian L.law] :
    (matchingComplexGaussianLaw L).law = L.law :=
  complex_gaussian_law_eq_of_second_moment _ _ (matching_complex_gaussian_second_moment L)

end PeriodicBands
