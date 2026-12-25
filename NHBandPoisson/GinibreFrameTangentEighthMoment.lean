module

public import NHBandPoisson.GinibreFrameTangentCovariance
public import NHBandPoisson.GaussianBoundedCovarianceMoments
public import Mathlib.Algebra.Order.Chebyshev

/-! The squared tangent norm has fixed moments at scale L/W. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

set_option maxHeartbeats 3000000 in
theorem integral_norm_evenPow_multivariateGaussian_le {I : Type*} [Fintype I] [DecidableEq I] (p : ℕ)
    {v : ℝ≥0} (hv : 0<v) {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (hCov : ((v:ℝ) • 1-S).PosSemidef) :
    let μ := multivariateGaussian (0:EuclideanSpace ℝ I) S
    Integrable (fun x ↦ ‖x‖^(2*(p+1))) μ ∧
      (∫ x, ‖x‖^(2*(p+1)) ∂μ)≤2*((2*(p+1)).factorial:ℝ)*Real.exp (1/2)*
        ((v:ℝ)*(Fintype.card I:ℝ))^(p+1) := by
  intro μ
  let E := EuclideanSpace ℝ I
  let σ := Real.sqrt (v:ℝ)
  let c := 2*((2*(p+1)).factorial:ℝ)*Real.exp (1/2)*(v:ℝ)^(p+1)
  let d := (Fintype.card I:ℝ)
  let F (x : E) := d^p*∑ i, |x i|^(2*(p+1))
  have hσ : 0<σ := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have hCoord (i : I) : Integrable (fun x : E ↦ |x i|^(2*(p+1))) μ ∧
      (∫ x : E, |x i|^(2*(p+1)) ∂μ)≤c := by
    let L := EuclideanSpace.proj (𝕜:=ℝ) i
    have hL : ‖L‖≤1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      change ‖x i‖≤‖x‖
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [Real.norm_eq_abs,sq_abs,EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    have hB : (v:ℝ)*‖L‖^2≤σ^2 := by
      rw [Real.sq_sqrt v.coe_nonneg]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hL 2) v.coe_nonneg).trans_eq (by ring)
    have h := integral_abs_pow_multivariateGaussian_dual_le hS hCov L hσ hB (2*(p+1))
    have he : σ^(2*(p+1))=(v:ℝ)^(p+1) := by
      rw [pow_mul,Real.sq_sqrt v.coe_nonneg]
    refine ⟨h.1,?_⟩
    exact h.2.trans_eq (by unfold c; rw [he])
  have hFI : Integrable F μ :=
    (integrable_finsetSum _ (fun i (_ : i ∈ Finset.univ) ↦ (hCoord i).1)).const_mul _
  have hDom (x : E) : ‖x‖^(2*(p+1))≤F x := by
    rw [pow_mul,EuclideanSpace.real_norm_sq_eq]
    have h := pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=fun i ↦ (x i)^2)
      (fun i _ ↦ sq_nonneg _) p
    change (∑ i, (x i)^2)^(p+1)≤_
    unfold F
    simp only [Finset.card_univ,← pow_mul] at h
    simpa only [pow_mul _ 2,sq_abs] using h
  have hI : Integrable (fun x : E ↦ ‖x‖^(2*(p+1))) μ := hFI.mono'
    (continuous_norm.pow (2*(p+1))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hDom x)
  refine ⟨hI,(integral_mono hI hFI hDom).trans ?_⟩
  unfold F
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ (hCoord i).1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ (hCoord i).2)) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold c d
  rw [mul_pow,pow_succ (Fintype.card I:ℝ) p]
  ring

theorem exists_integral_norm_ginibreFrameTangentCoordinates_evenPow_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W → ∀ n : ℕ,
      let μ := ginibrePositiveFrameTangentGaussian k n q W
      let Q (x : GinibreHermitianComponent k → RingIncrements (n+1)) :=
        ‖ginibreFrameTangentCoordinates x‖^(2*(p+1))
      Integrable Q μ ∧ (∫ x, Q x ∂μ)≤K*((n+1:ℝ)/W)^(p+1) := by
  obtain ⟨D,hD,hCov⟩ := exists_ginibreFrameTangentCoordinates_covariance_bound hδ hδ'
  let d := (Fintype.card (GinibreHermitianComponent k):ℝ)
  let K := 2*((2*(p+1)).factorial:ℝ)*Real.exp (1/2)
  refine ⟨K*(D*(1+d))^(p+1),by unfold K d; positivity,?_⟩
  intro q W hq hq' hW n μ Q
  obtain ⟨S,hS,hSD,hLaw⟩ := hCov k n hq hq' hW
  let v := (D/W).toNNReal
  have hv : (v:ℝ)=D/W := Real.coe_toNNReal _ (by positivity)
  have hv' : 0<v := by exact_mod_cast (show 0<(v:ℝ) by rw [hv]; positivity)
  have h := integral_norm_evenPow_multivariateGaussian_le p hv' hS hSD
  let F (y : EuclideanSpace ℝ (Fin (n+1) × GinibreHermitianComponent k)) := ‖y‖^(2*(p+1))
  let f := ginibreFrameTangentCoordinates (k:=k) (n:=n)
  have hF : Integrable F (μ.map f) := by rw [hLaw]; exact h.1
  have hf : Measurable f := measurable_ginibreFrameTangentCoordinates
  refine ⟨hF.comp_measurable hf,?_⟩
  change (∫ x, F (f x) ∂μ)≤_
  rw [← integral_map hf.aemeasurable hF.aestronglyMeasurable,hLaw]
  refine h.2.trans ?_
  rw [hv,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change K*((D/W)*((n+1:ℝ)*d))^(p+1)≤K*(D*(1+d))^(p+1)*((n+1:ℝ)/W)^(p+1)
  rw [mul_assoc K,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by
      have he : D/W*((n+1:ℝ)*d)=(D*d)*((n+1:ℝ)/W) := by ring
      rw [he]
      gcongr
      exact le_add_of_nonneg_left zero_le_one) (p+1)) (by unfold K; positivity)

theorem integral_norm_pow_eight_multivariateGaussian_le {I : Type*} [Fintype I] [DecidableEq I]
    {v : ℝ≥0} (hv : 0<v) {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (hCov : ((v:ℝ) • 1-S).PosSemidef) :
    let μ := multivariateGaussian (0:EuclideanSpace ℝ I) S
    Integrable (fun x ↦ ‖x‖^8) μ ∧
      (∫ x, ‖x‖^8 ∂μ)≤2*((8:ℕ).factorial:ℝ)*Real.exp (1/2)*
        ((v:ℝ)*(Fintype.card I:ℝ))^4 :=
  integral_norm_evenPow_multivariateGaussian_le 3 hv hS hCov

theorem exists_integral_norm_ginibreFrameTangentCoordinates_pow_eight_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W → ∀ n : ℕ,
      let μ := ginibrePositiveFrameTangentGaussian k n q W
      let Q (x : GinibreHermitianComponent k → RingIncrements (n+1)) :=
        ‖ginibreFrameTangentCoordinates x‖^8
      Integrable Q μ ∧ (∫ x, Q x ∂μ)≤K*((n+1:ℝ)/W)^4 :=
  exists_integral_norm_ginibreFrameTangentCoordinates_evenPow_le hδ hδ' k 3

end NHBandPoisson
