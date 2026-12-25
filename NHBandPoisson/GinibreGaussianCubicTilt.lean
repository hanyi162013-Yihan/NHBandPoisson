module

public import NHBandPoisson.GinibreGaussianClippedQuartic
public import NHBandPoisson.GaussianGradientExponentialMoment

/-! A bounded smooth tilt with clipped-quartic gradient control has an extensive Gaussian moment. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace NHBandPoisson

theorem exists_integral_exp_ginibreGaussianTilt_le_of_gradient_uniform :
    ∃ C > (0:ℝ), ∀ {v : ℝ≥0}, 0<v → ∀ {I : Type*} [Fintype I] [DecidableEq I] {S : Matrix I I ℝ},
      S.PosSemidef → ((v:ℝ) • (1:Matrix I I ℝ)-S).PosSemidef →
      ∀ (F : EuclideanSpace ℝ I → ℝ), ContDiff ℝ 1 F → (∃ M : ℝ, ∀ x, |F x|≤M) →
      ∀ {T A K : ℝ}, 0≤A → 0≤K →
      (∀ x, ‖fderiv ℝ F x‖^2≤A*∑ i, min ((x i)^4) (T^2*(x i)^2)) →
      let μ := multivariateGaussian (0:EuclideanSpace ℝ I) S
      (∀ L : EuclideanSpace ℝ I →L[ℝ] ℝ, Integrable (fun y ↦ Real.exp (L y)) μ ∧
        (∫ y, Real.exp (L y) ∂μ)≤Real.exp (K*‖L‖^2)) →
      ∀ t : ℝ, let b := K*(Real.pi/2*t)^2*A
      2*b*T^2≤(4*(v:ℝ))⁻¹ →
      (∫ x, Real.exp (t*(F x-∫ y, F y ∂μ)) ∂μ)≤Real.exp (C*(v:ℝ)^2*b*Fintype.card I) := by
  obtain ⟨C,hC,hQuartic⟩ := exists_integral_exp_ginibreClippedQuartic_le_uniform
  refine ⟨C,hC,?_⟩
  intro v hv I _ _ S hS hCov F hSmooth hB T A K hA hK hGrad μ hL t b hSmall
  obtain ⟨M,hM⟩ := hB
  let E := EuclideanSpace ℝ I
  let U (x : E) := Real.exp (b*∑ i, min ((x i)^4) (T^2*(x i)^2))
  let Z (x : E) := Real.exp (K*(Real.pi/2*t)^2*‖fderiv ℝ F x‖^2)
  have hb : 0≤b := by unfold b; positivity
  have hU : Integrable U μ ∧ (∫ x, U x ∂μ)≤Real.exp (C*(v:ℝ)^2*b*Fintype.card I) :=
    hQuartic hv hS hCov T hb hSmall
  have hDom (x : E) : Z x≤U x := by
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left (hGrad x) (by positivity)).trans_eq ?_
    unfold b
    ring
  have hZ : Continuous Z := Real.continuous_exp.comp
    (((hSmooth.continuous_fderiv (by norm_num)).norm.pow 2).const_mul (K*(Real.pi/2*t)^2))
  have hZI : Integrable Z μ := hU.1.mono' hZ.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hDom x)
  have hMean : μ[id]=0 := integral_id_multivariateGaussian'
  exact (integral_exp_centered_gaussian_le_integral_exp_fderiv_sq hMean hSmooth hM hL t hZI).trans
    ((integral_mono hZI hU.1 hDom).trans hU.2)


theorem exists_integral_exp_ginibreGaussianTilt_le_of_gradient {v : ℝ≥0} (hv : 0<v) :
    ∃ C > (0:ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] {S : Matrix I I ℝ},
      S.PosSemidef → ((v:ℝ) • (1:Matrix I I ℝ)-S).PosSemidef →
      ∀ (F : EuclideanSpace ℝ I → ℝ), ContDiff ℝ 1 F → (∃ M : ℝ, ∀ x, |F x|≤M) →
      ∀ {T A K : ℝ}, 0≤A → 0≤K →
      (∀ x, ‖fderiv ℝ F x‖^2≤A*∑ i, min ((x i)^4) (T^2*(x i)^2)) →
      let μ := multivariateGaussian (0:EuclideanSpace ℝ I) S
      (∀ L : EuclideanSpace ℝ I →L[ℝ] ℝ, Integrable (fun y ↦ Real.exp (L y)) μ ∧
        (∫ y, Real.exp (L y) ∂μ)≤Real.exp (K*‖L‖^2)) →
      ∀ t : ℝ, let b := K*(Real.pi/2*t)^2*A
      2*b*T^2≤(4*(v:ℝ))⁻¹ →
      (∫ x, Real.exp (t*(F x-∫ y, F y ∂μ)) ∂μ)≤Real.exp (C*b*Fintype.card I) := by
  obtain ⟨C,hC,h⟩ := exists_integral_exp_ginibreGaussianTilt_le_of_gradient_uniform
  exact ⟨C*(v:ℝ)^2,by positivity,h hv⟩

end NHBandPoisson
