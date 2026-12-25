module

public import PeriodicBands.GaussianFourierKernel
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # A shift decreases the Gaussian quadratic Laplace integral, proved by Fourier duality -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_affine_laplace_fourier (B : D →L[ℝ] E) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    ((∫ x : D, Real.exp (-a * ‖u + B x‖ ^ 2) ∂stdGaussian D) : ℂ) =
      ∫ y : E, Complex.exp (((Real.sqrt (2 * a) * ⟪y, u⟫ : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-a * ‖B.adjoint y‖ ^ 2) : ℂ) ∂stdGaussian E := by
  let F : E × D → ℂ := fun p =>
    Complex.exp (((Real.sqrt (2 * a) * ⟪p.1, u + B p.2⟫ : ℝ) : ℂ) * Complex.I)
  have hNorm (p : E × D) : ‖F p‖ = 1 := by
    simp [F, Complex.norm_exp, Complex.mul_re]
  have hJoint : Integrable F ((stdGaussian E).prod (stdGaussian D)) :=
    (MemLp.of_bound (p := (1 : ENNReal)) (by fun_prop) 1 (ae_of_all _ (fun p => (hNorm p).le))).integrable (by norm_num)
  have hAdj (y : E) (x : D) : ⟪y, B x⟫ = ⟪x, B.adjoint y⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hInner (y : E) : (∫ x : D, F (y, x) ∂stdGaussian D) =
      Complex.exp (((Real.sqrt (2 * a) * ⟪y, u⟫ : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-a * ‖B.adjoint y‖ ^ 2) : ℂ) := by
    dsimp only [F]
    simp_rw [inner_add_right, hAdj, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [integral_const_mul, gaussian_fourier_squared_norm_kernel ha]
  calc
    _ = ∫ x : D, ∫ y : E, F (y, x) ∂stdGaussian E ∂stdGaussian D := by
      simp only [F, gaussian_fourier_squared_norm_kernel ha, integral_complex_ofReal]
    _ = ∫ y : E, ∫ x : D, F (y, x) ∂stdGaussian D ∂stdGaussian E :=
      (integral_integral_swap hJoint).symm
    _ = _ := by simp_rw [hInner]

theorem gaussian_affine_laplace_le_centered (B : D →L[ℝ] E) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : D, Real.exp (-a * ‖u + B x‖ ^ 2) ∂stdGaussian D) ≤
      ∫ x : D, Real.exp (-a * ‖B x‖ ^ 2) ∂stdGaussian D := by
  have hAff := gaussian_affine_laplace_fourier B u ha
  have hCenter := gaussian_affine_laplace_fourier B 0 ha
  have hCenterEq : (∫ x : D, Real.exp (-a * ‖B x‖ ^ 2) ∂stdGaussian D) =
      ∫ y : E, Real.exp (-a * ‖B.adjoint y‖ ^ 2) ∂stdGaussian E := by
    apply Complex.ofReal_injective
    simpa only [zero_add, inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul, integral_complex_ofReal] using hCenter
  have hPoint (y : E) :
      ‖Complex.exp (((Real.sqrt (2 * a) * ⟪y, u⟫ : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-a * ‖B.adjoint y‖ ^ 2) : ℂ)‖ = Real.exp (-a * ‖B.adjoint y‖ ^ 2) := by
    rw [norm_mul]
    have hPhase : ‖Complex.exp (((Real.sqrt (2 * a) * ⟪y, u⟫ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    rw [hPhase, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hNorm := norm_integral_le_integral_norm (μ := stdGaussian E)
    (f := fun y : E => Complex.exp (((Real.sqrt (2 * a) * ⟪y, u⟫ : ℝ) : ℂ) * Complex.I) *
      (Real.exp (-a * ‖B.adjoint y‖ ^ 2) : ℂ))
  rw [← hAff, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))] at hNorm
  simp_rw [hPoint] at hNorm
  exact hNorm.trans_eq hCenterEq.symm

end PeriodicBands
