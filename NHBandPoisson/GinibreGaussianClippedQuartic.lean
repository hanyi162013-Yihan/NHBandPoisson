module

public import NHBandPoisson.GaussianCovarianceConvexComparison
public import NHBandPoisson.GaussianIsotropicProduct
public import NHBandPoisson.GinibreQuarticGaussianMoment
public import Mathlib.MeasureTheory.Integral.Pi

/-! A clipped quartic cost under any bounded Gaussian covariance has extensive exponential control. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped NNReal

namespace NHBandPoisson

private theorem convexOn_exp_sum_ginibreQuarticEnvelope {I : Type*} [Fintype I] {b : ℝ}
    (hb : 0≤b) (T : ℝ) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ I ↦
      Real.exp (b*∑ i, ginibreQuarticConvexEnvelope T (x i))) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  let F (x : EuclideanSpace ℝ I) := ∑ i, ginibreQuarticConvexEnvelope T (x i)
  have hF : F (u • x+v • y) ≤ u*F x+v*F y := by
    unfold F
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := (convexOn_ginibreQuarticConvexEnvelope T).2
      (mem_univ (x i)) (mem_univ (y i)) hu hv huv
    simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using h
  change Real.exp (b*F (u • x+v • y))≤u*Real.exp (b*F x)+v*Real.exp (b*F y)
  calc
    _ ≤ Real.exp (b*(u*F x+v*F y)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hF hb)
    _ = Real.exp (u*(b*F x)+v*(b*F y)) := by congr 1; ring
    _ ≤ _ := convexOn_exp.2 (mem_univ (b*F x)) (mem_univ (b*F y)) hu hv huv

theorem exists_integral_exp_ginibreClippedQuartic_le_uniform :
    ∃ C > (0:ℝ), ∀ {v : ℝ≥0}, 0<v → ∀ {I : Type*} [Fintype I] [DecidableEq I] {S : Matrix I I ℝ},
      S.PosSemidef → ((v:ℝ) • (1:Matrix I I ℝ)-S).PosSemidef →
      ∀ (T : ℝ) {b : ℝ}, 0≤b → 2*b*T^2≤(4*(v:ℝ))⁻¹ →
      let μ := multivariateGaussian (0:EuclideanSpace ℝ I) S
      let F (x : EuclideanSpace ℝ I) := Real.exp (b*∑ i, min ((x i)^4) (T^2*(x i)^2))
      Integrable F μ ∧ (∫ x, F x ∂μ) ≤ Real.exp (C*(v:ℝ)^2*b*Fintype.card I) := by
  obtain ⟨C,hC,hScalar⟩ := exists_integral_exp_ginibreQuarticEnvelope_le_uniform
  refine ⟨C,hC,?_⟩
  intro v hv I _ _ S hS hD T b hb hSmall μ F
  let E := EuclideanSpace ℝ I
  let D := (v:ℝ) • (1:Matrix I I ℝ)-S
  let ν := multivariateGaussian (0:E) ((v:ℝ) • (1:Matrix I I ℝ))
  let η := gaussianReal 0 v
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  let G (x : E) := Real.exp (b*∑ i, ginibreQuarticConvexEnvelope T (x i))
  let p (x : ℝ) := Real.exp (b*ginibreQuarticConvexEnvelope T x)
  have hG : Continuous G := Real.continuous_exp.comp
    ((continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_ginibreQuarticConvexEnvelope T).comp
        (EuclideanSpace.proj (𝕜:=ℝ) i).continuous).const_mul b)
  have hF : Continuous F := by unfold F; fun_prop
  have hLaw : (Measure.pi (fun _ : I ↦ η)).map e = ν :=
    (multivariateGaussian_zero_isotropic_eq_pi (I:=I) v).symm
  have hp : Integrable p η ∧ (∫ x, p x ∂η)≤Real.exp (C*(v:ℝ)^2*b) := hScalar hv T hb hSmall
  have he (x : I → ℝ) : G (e x)=∏ i, p (x i) := by
    change Real.exp (b*∑ i, ginibreQuarticConvexEnvelope T (x i))=_
    rw [Finset.mul_sum,Real.exp_sum]
  have hGI : Integrable G ν := by
    rw [← hLaw,integrable_map_measure hG.aestronglyMeasurable e.measurable.aemeasurable]
    change Integrable (fun x ↦ G (e x)) _
    simp only [he]
    exact Integrable.fintype_prod_dep (fun _ : I ↦ hp.1)
  have hGν : (∫ x, G x ∂ν)≤Real.exp (C*(v:ℝ)^2*b*Fintype.card I) := by
    rw [← hLaw,integral_map e.measurable.aemeasurable hG.aestronglyMeasurable]
    simp only [he,integral_fintype_prod_eq_prod,Finset.prod_const,Finset.card_univ]
    have hn : 0≤∫ x, p x ∂η := integral_nonneg fun _ ↦ Real.exp_nonneg _
    exact (pow_le_pow_left₀ hn hp.2 _).trans_eq (by rw [← Real.exp_nat_mul]; ring)
  have hSD : S+D=(v:ℝ) • (1:Matrix I I ℝ) := by unfold D; abel
  have hJ := integral_le_of_multivariateGaussian_covariance_add hS hD hG
    (convexOn_exp_sum_ginibreQuarticEnvelope hb T) (fun _ ↦ Real.exp_nonneg _)
    (show Integrable G (multivariateGaussian (0:E) (S+D)) by rw [hSD]; exact hGI)
  rw [hSD] at hJ
  have hDom (x : E) : F x≤G x := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      min_quartic_quadratic_le_ginibreQuarticConvexEnvelope T (x i)) hb
  have hFI : Integrable F μ := hJ.1.mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hDom x)
  exact ⟨hFI,(integral_mono hFI hJ.1 hDom).trans (hJ.2.trans hGν)⟩


theorem exists_integral_exp_ginibreClippedQuartic_le {v : ℝ≥0} (hv : 0<v) :
    ∃ C > (0:ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] {S : Matrix I I ℝ},
      S.PosSemidef → ((v:ℝ) • (1:Matrix I I ℝ)-S).PosSemidef →
      ∀ (T : ℝ) {b : ℝ}, 0≤b → 2*b*T^2≤(4*(v:ℝ))⁻¹ →
      let μ := multivariateGaussian (0:EuclideanSpace ℝ I) S
      let F (x : EuclideanSpace ℝ I) := Real.exp (b*∑ i, min ((x i)^4) (T^2*(x i)^2))
      Integrable F μ ∧ (∫ x, F x ∂μ) ≤ Real.exp (C*b*Fintype.card I) := by
  obtain ⟨C,hC,h⟩ := exists_integral_exp_ginibreClippedQuartic_le_uniform
  exact ⟨C*(v:ℝ)^2,by positivity,h hv⟩

end NHBandPoisson
