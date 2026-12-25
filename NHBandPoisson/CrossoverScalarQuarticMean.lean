module

public import NHBandPoisson.CrossoverScalarQuarticGaussian
public import NHBandPoisson.CrossoverGaussianWickOrthogonality

/-! The stationary quartic mean depends continuously on the
single-site variance and the adjacent covariance. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

def crossoverScalarQuarticGaussianMean (q v c : ℝ) : ℝ :=
  ((5*q-2)/648)*(6*v^2)+((4*q-1)/162)*(6*v*c)+((2*q-1)/108)*(v^2+2*c^2)

theorem continuous_crossoverScalarQuarticGaussianMean :
    Continuous (fun (x : ℝ × ℝ × ℝ) ↦ crossoverScalarQuarticGaussianMean x.1 x.2.1 x.2.2) := by
  unfold crossoverScalarQuarticGaussianMean
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_crossoverScalarActionQuartic_of_gaussian_pair
    (μ : Measure E) [IsGaussian μ] (X Y : E →L[ℝ] ℝ)
    (hX : (∫ z, X z ∂μ)=0) (hY : (∫ z, Y z ∂μ)=0)
    (v : ℝ) (hVX : variance X μ=v) (hVY : variance Y μ=v) (q : ℝ) :
    (∫ z, crossoverScalarActionQuartic q (X z) (Y z) ∂μ) =
      crossoverScalarQuarticGaussianMean q v (covariance X Y μ) := by
  let c := covariance X Y μ
  have hC : covariance Y X μ=c := covariance_comm Y X
  have hXX : covariance X X μ=v :=
    (covariance_self (X.continuous.measurable.aemeasurable)).trans hVX
  have hYY : covariance Y Y μ=v :=
    (covariance_self (Y.continuous.measurable.aemeasurable)).trans hVY
  obtain ⟨hX₄,hX₄'⟩ := integrable_and_integral_gaussian_sq_mul_mul μ X X X hX hX hX
  obtain ⟨hY₄,hY₄'⟩ := integrable_and_integral_gaussian_sq_mul_mul μ Y Y Y hY hY hY
  obtain ⟨hX₃,hX₃'⟩ := integrable_and_integral_gaussian_sq_mul_mul μ X X Y hX hX hY
  obtain ⟨hY₃,hY₃'⟩ := integrable_and_integral_gaussian_sq_mul_mul μ Y Y X hY hY hX
  obtain ⟨hXY,hXY'⟩ := integrable_and_integral_gaussian_sq_mul_mul μ X Y Y hX hY hY
  let F (z : E) := (X z)^2*X z*X z + (Y z)^2*Y z*Y z
  let G (z : E) := (X z)^2*X z*Y z + (Y z)^2*Y z*X z
  let H (z : E) := (X z)^2*Y z*Y z
  let α := (5*q-2)/648
  let β := (4*q-1)/162
  let γ := (2*q-1)/108
  have hF : Integrable F μ := hX₄.add hY₄
  have hG : Integrable G μ := hX₃.add hY₃
  have hH : Integrable H μ := hXY
  have he (z : E) : crossoverScalarActionQuartic q (X z) (Y z)=α*F z+β*G z+γ*H z := by
    unfold crossoverScalarActionQuartic F G H α β γ
    ring
  simp_rw [he]
  have h₀ : (∫ z, α*F z+β*G z+γ*H z ∂μ) =
      (∫ z, α*F z+β*G z ∂μ)+(∫ z, γ*H z ∂μ) :=
    integral_add ((hF.const_mul α).add (hG.const_mul β)) (hH.const_mul γ)
  have h₁ : (∫ z, α*F z+β*G z ∂μ) = (∫ z, α*F z ∂μ)+(∫ z, β*G z ∂μ) :=
    integral_add (hF.const_mul α) (hG.const_mul β)
  rw [h₀,h₁,integral_const_mul,integral_const_mul,integral_const_mul]
  have hF' : (∫ z, F z ∂μ)=6*v^2 := by
    rw [show (∫ z, F z ∂μ)=
      (∫ z, (X z)^2*X z*X z ∂μ)+(∫ z, (Y z)^2*Y z*Y z ∂μ) from integral_add hX₄ hY₄]
    rw [hX₄',hY₄',hXX,hYY,hVX,hVY]
    ring
  have hG' : (∫ z, G z ∂μ)=6*v*c := by
    rw [show (∫ z, G z ∂μ)=
      (∫ z, (X z)^2*X z*Y z ∂μ)+(∫ z, (Y z)^2*Y z*X z ∂μ) from integral_add hX₃ hY₃]
    rw [hX₃',hY₃',hXX,hYY,hVX,hVY,hC]
    change v*c+2*v*c+(v*c+2*v*c)=6*v*c
    ring
  have hH' : (∫ z, H z ∂μ)=v^2+2*c^2 := by
    change (∫ z, (X z)^2*Y z*Y z ∂μ)=_
    rw [hXY',hVX,hYY]
    unfold c
    ring
  rw [hF',hG',hH']
  rfl

end NHBandPoisson
