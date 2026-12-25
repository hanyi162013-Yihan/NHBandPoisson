module

public import NHBandPoisson.GaussianMixedFourthMoment
public import NHBandPoisson.CrossoverScalarCubic

/-! Wick ordering removes the covariance of a scalar cubic with
every centered Gaussian linear observation, including each
linear partial sum in Section 16. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]

set_option maxHeartbeats 4400000 in
theorem integrable_and_integral_gaussian_sq_mul_mul
    (X Y Z : E →L[ℝ] ℝ)
    (hX₀ : ∫ p, X p ∂μ=0) (hY₀ : ∫ p, Y p ∂μ=0) (hZ₀ : ∫ p, Z p ∂μ=0) :
    Integrable (fun p ↦ (X p)^2*Y p*Z p) μ ∧
      (∫ p, (X p)^2*Y p*Z p ∂μ)=variance X μ*covariance Y Z μ+
        2*covariance X Y μ*covariance X Z μ := by
  have hY := IsGaussian.memLp_dual μ Y 2 (by norm_num)
  have hZ := IsGaussian.memLp_dual μ Z 2 (by norm_num)
  have hX := IsGaussian.memLp_dual μ X 2 (by norm_num)
  have hYi := IsGaussian.integrable_dual μ Y
  have hZi := IsGaussian.integrable_dual μ Z
  have hPair (A : E →L[ℝ] ℝ) : HasGaussianLaw (fun p ↦ (X p,A p)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun (X.prod A)
  have hAdd : ∫ p, (Y+Z) p ∂μ=0 := by
    change (∫ p, Y p+Z p ∂μ)=0
    rw [integral_add hYi hZi,hY₀,hZ₀,add_zero]
  have hSub : ∫ p, (Y-Z) p ∂μ=0 := by
    change (∫ p, Y p-Z p ∂μ)=0
    rw [integral_sub hYi hZi,hY₀,hZ₀,sub_zero]
  obtain ⟨hPI,hP⟩ :=
    integrable_and_integral_sq_mul_sq_of_centered_gaussian_pair (hPair (Y+Z)) hX₀ hAdd
  obtain ⟨hQI,hQ⟩ :=
    integrable_and_integral_sq_mul_sq_of_centered_gaussian_pair (hPair (Y-Z)) hX₀ hSub
  let A (p : E) := (X p)^2*((Y+Z) p)^2
  let B (p : E) := (X p)^2*((Y-Z) p)^2
  let C (p : E) := (X p)^2*Y p*Z p
  have hAB (p : E) : (A p-B p)/4=C p := by
    simp only [A,B,C,add_apply,sub_apply]
    ring
  have hC : Integrable C μ := ((hPI.sub hQI).div_const 4).congr (Filter.Eventually.of_forall hAB)
  refine ⟨hC,?_⟩
  have h : (∫ p, C p ∂μ)=(∫ p, (A p-B p)/4 ∂μ) :=
    (integral_congr_ae (μ:=μ) (Filter.Eventually.of_forall hAB)).symm
  rw [integral_div,integral_sub hPI hQI,hP,hQ] at h
  rw [show variance (fun p ↦ (Y+Z) p) μ=_ from variance_add hY hZ,
    show variance (fun p ↦ (Y-Z) p) μ=_ from variance_sub hY hZ,
    show covariance X (fun p ↦ (Y+Z) p) μ=_ from covariance_add_right hX hY hZ,
    show covariance X (fun p ↦ (Y-Z) p) μ=_ from covariance_sub_right hX hY hZ] at h
  change (∫ p, C p ∂μ)=_
  linear_combination h

set_option maxHeartbeats 3600000 in
theorem integrable_and_integral_gaussian_mixedWickCubic_mul_linear
    (X Y Z : E →L[ℝ] ℝ)
    (hX₀ : ∫ p, X p ∂μ=0) (hY₀ : ∫ p, Y p ∂μ=0) (hZ₀ : ∫ p, Z p ∂μ=0) :
    Integrable (fun p ↦ ((X p)^2*Y p-variance X μ*Y p-2*covariance X Y μ*X p)*Z p) μ ∧
      (∫ p, ((X p)^2*Y p-variance X μ*Y p-2*covariance X Y μ*X p)*Z p ∂μ)=0 := by
  obtain ⟨hI,h⟩ := integrable_and_integral_gaussian_sq_mul_mul μ X Y Z hX₀ hY₀ hZ₀
  have hX := IsGaussian.memLp_dual μ X 2 (by norm_num)
  have hY := IsGaussian.memLp_dual μ Y 2 (by norm_num)
  have hZ := IsGaussian.memLp_dual μ Z 2 (by norm_num)
  have hXZ : Integrable (fun p ↦ X p*Z p) μ := hX.integrable_mul hZ
  have hYZ : Integrable (fun p ↦ Y p*Z p) μ := hY.integrable_mul hZ
  have hXZ' : (∫ p, X p*Z p ∂μ)=covariance X Z μ := by
    rw [covariance_eq_sub hX hZ,hX₀,hZ₀,zero_mul,sub_zero]
    rfl
  have hYZ' : (∫ p, Y p*Z p ∂μ)=covariance Y Z μ := by
    rw [covariance_eq_sub hY hZ,hY₀,hZ₀,zero_mul,sub_zero]
    rfl
  have hTerm (p : E) : ((X p)^2*Y p-variance X μ*Y p-2*covariance X Y μ*X p)*Z p=
      (X p)^2*Y p*Z p-variance X μ*(Y p*Z p)-2*covariance X Y μ*(X p*Z p) := by ring
  let f (p : E) := (X p)^2*Y p*Z p
  let g (p : E) := variance X μ*(Y p*Z p)
  let k (p : E) := 2*covariance X Y μ*(X p*Z p)
  have hg : Integrable g μ := hYZ.const_mul _
  have hk : Integrable k μ := hXZ.const_mul _
  have hf : Integrable f μ := hI
  refine ⟨((hf.sub hg).sub hk).congr (Filter.Eventually.of_forall (fun p ↦ (hTerm p).symm)),?_⟩
  simp_rw [hTerm]
  change (∫ p, (f-g) p-k p ∂μ)=0
  rw [integral_sub (hf.sub hg) hk]
  have hh := integral_sub hf hg
  change (∫ p, (f-g) p ∂μ)=(∫ p, f p ∂μ)-(∫ p, g p ∂μ) at hh
  rw [hh]
  unfold f g k
  rw [integral_const_mul,integral_const_mul,h,hXZ',hYZ']
  ring

set_option maxHeartbeats 4500000 in
theorem integral_crossoverScalarCubicSum_mul_gaussianLinear
    {J : Type*} [Fintype J] (e : Equiv.Perm J) (q v c : ℝ)
    (X : J → E →L[ℝ] ℝ) (Z : E →L[ℝ] ℝ)
    (hX₀ : ∀ i, ∫ p, X i p ∂μ=0) (hZ₀ : ∫ p, Z p ∂μ=0)
    (hVar : ∀ i, variance (X i) μ=v) (hCov : ∀ i, covariance (X (e i)) (X i) μ=c)
    (d : E → ℝ) :
    (∫ p, (∑ i, crossoverScalarActionCubic q (X (e i) p+d p) (X i p+d p))*Z p ∂μ)=0 := by
  let W (i j : J) (p : E) :=
    ((X i p)^2*X j p-variance (X i) μ*X j p-2*covariance (X i) (X j) μ*X i p)*Z p
  have hW (i j : J) : Integrable (W i j) μ ∧ (∫ p, W i j p ∂μ)=0 :=
    integrable_and_integral_gaussian_mixedWickCubic_mul_linear μ (X i) (X j) Z (hX₀ i) (hX₀ j) hZ₀
  have hDiag (i : J) : covariance (X i) (X i) μ=v := by
    rw [covariance_self (X i).continuous.measurable.aemeasurable,hVar i]
  have hReverse (i : J) : covariance (X i) (X (e i)) μ=c :=
    (covariance_comm (X:=X i) (Y:=X (e i)) (μ:=μ)).trans (hCov i)
  let a := (3*q+2)/162
  let b : ℝ := 1/54
  have hTerm (i : J) (p : E) :
      crossoverScalarActionWickCubic q v c (X (e i) p) (X i p)*Z p=
        a*(W i i p-W (e i) (e i) p)+b*(W i (e i) p-W (e i) i p) := by
    simp only [W,crossoverScalarActionWickCubic,hVar,hDiag,hCov,hReverse,a,b]
    ring
  have hI (i : J) : Integrable
      (fun p ↦ a*(W i i p-W (e i) (e i) p)+b*(W i (e i) p-W (e i) i p)) μ :=
    (((hW i i).1.sub (hW (e i) (e i)).1).const_mul _).add
      (((hW i (e i)).1.sub (hW (e i) i).1).const_mul _)
  have hZed (i : J) :
      (∫ p, a*(W i i p-W (e i) (e i) p)+b*(W i (e i) p-W (e i) i p) ∂μ)=0 := by
    let f := W i i-W (e i) (e i)
    let g := W i (e i)-W (e i) i
    have hf : Integrable f μ := (hW i i).1.sub (hW (e i) (e i)).1
    have hg : Integrable g μ := (hW i (e i)).1.sub (hW (e i) i).1
    change (∫ p, a*f p+b*g p ∂μ)=0
    rw [integral_add (hf.const_mul a) (hg.const_mul b),integral_const_mul,integral_const_mul]
    have hF : (∫ p, f p ∂μ)=0 := by
      rw [show (∫ p, f p ∂μ)=(∫ p, W i i p ∂μ)-(∫ p, W (e i) (e i) p ∂μ)
        from integral_sub (hW i i).1 (hW (e i) (e i)).1,(hW i i).2,(hW (e i) (e i)).2,sub_self]
    have hG : (∫ p, g p ∂μ)=0 := by
      rw [show (∫ p, g p ∂μ)=(∫ p, W i (e i) p ∂μ)-(∫ p, W (e i) i p ∂μ)
        from integral_sub (hW i (e i)).1 (hW (e i) i).1,(hW i (e i)).2,(hW (e i) i).2,sub_self]
    rw [hF,hG,mul_zero,mul_zero,add_zero]
  have hSum (p : E) : (∑ i, crossoverScalarActionCubic q (X (e i) p+d p) (X i p+d p))=
      ∑ i, crossoverScalarActionWickCubic q v c (X (e i) p) (X i p) :=
    (sum_crossoverScalarActionCubic_add e q (d p) (fun i ↦ X i p)).trans
      (by simpa only [add_zero] using (sum_crossoverScalarActionWickCubic e q v c 0 (fun i ↦ X i p)).symm)
  simp_rw [hSum,Finset.sum_mul,hTerm]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hI i)]
  exact Finset.sum_eq_zero (fun i _ ↦ hZed i)

end NHBandPoisson
