module

public import NHBandPoisson.QuadraticRingInterpolatedWeights
public import NHBandPoisson.GaussianFourthMoment
public import NHBandPoisson.UnitDyadicPathTightness

/-! The interpolated Gaussian ring profiles satisfy the uniform
fourth-moment increment bound for path tightness. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix InnerProductSpace Topology

namespace NHBandPoisson

theorem dotProduct_flatScorePrecision_inv_mulVec_le {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) {ℓ : ℕ} (u : Fin ℓ → ℝ) :
    u ⬝ᵥ ((flatScorePrecision q ℓ)⁻¹ *ᵥ u) ≤ (∑ i, u i^2)/(2*δ/9) := by
  let H := flatScorePrecision q ℓ
  let v := H⁻¹ *ᵥ u
  let a := 2*δ/9
  let A := ∑ i, u i^2
  let B := ∑ i, v i^2
  have ha : 0 < a := by unfold a; positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hDet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp
    (posDef_flatScorePrecision hq hδ hδ' hBulk ℓ).isUnit
  have hv : flatScoreLinear q ℓ v = u := by
    change flatScoreLinear q ℓ (H⁻¹ *ᵥ u) = u
    rw [← flatScorePrecision_mulVec,Matrix.mulVec_mulVec]
    change (H*H⁻¹) *ᵥ u = u
    rw [H.mul_nonsing_inv hDet,Matrix.one_mulVec]
  have hV : B ≤ A/a^2 := by
    have h := sum_sq_le_sum_sq_flatScoreLinear_div hq hδ hδ' hBulk v
    rwa [hv] at h
  change (∑ i, u i*v i) ≤ A/a
  apply le_of_sq_le_sq _ (div_nonneg hA ha.le)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  change (∑ i, u i*v i)^2 ≤ A*B at h
  refine h.trans ((mul_le_mul_of_nonneg_left hV hA).trans_eq ?_)
  rw [div_pow]
  ring

def quadraticRingInterpolatedPath (ℓ : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (Fin ℓ) →L[ℝ] C(unitInterval, ℝ) :=
  c • ∑ i, (PiLp.proj 2 (fun _ : Fin ℓ ↦ ℝ) i).smulRight
    ⟨fun t ↦ quadraticRingCenteredPrefixWeight ℓ (t : ℝ) i,
      ((continuous_quadraticRingPrefixWeight ℓ i).sub continuous_id).comp continuous_subtype_val⟩

theorem quadraticRingInterpolatedPath_apply {ℓ : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin ℓ))
    (t : unitInterval) :
    quadraticRingInterpolatedPath ℓ c x t =
      c * ∑ i, x i*quadraticRingCenteredPrefixWeight ℓ (t : ℝ) i := by
  simp only [quadraticRingInterpolatedPath,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,PiLp.proj_apply,ContinuousMap.smul_apply,
    ContinuousMap.sum_apply,smul_eq_mul]
  rfl

theorem quadraticRingInterpolatedPath_zero {ℓ : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) :
    quadraticRingInterpolatedPath ℓ c x 0 = 0 := by
  rw [quadraticRingInterpolatedPath_apply]
  have h (i : Fin ℓ) : quadraticRingCenteredPrefixWeight ℓ (0:unitInterval) i = 0 := by
    change quadraticRingCenteredPrefixWeight ℓ 0 i = 0
    simp only [quadraticRingCenteredPrefixWeight,quadraticRingPrefixWeight,mul_zero,zero_sub,
      max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg (α:=ℝ) i.val)),min_eq_right zero_le_one,sub_zero]
  simp_rw [h,mul_zero,Finset.sum_const_zero,mul_zero]

def quadraticRingInterpolatedPathLaw (q W : ℝ) (ℓ : ℕ) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  let μ := quadraticRingReferenceGaussian q W ℓ
  let T := quadraticRingInterpolatedPath ℓ (Real.sqrt (W/(ℓ : ℝ)))
  let _ : IsProbabilityMeasure μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  ⟨μ.map T,(Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).mpr inferInstance⟩

set_option maxHeartbeats 5200000 in
theorem fourth_increment_quadraticRingInterpolatedPathLaw {q δ W : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (s t : unitInterval) :
    let P : Measure C(unitInterval, ℝ) := quadraticRingInterpolatedPathLaw q W ℓ
    Integrable (fun f ↦ dist (f s) (f t)^4) P ∧
      (∫ f, dist (f s) (f t)^4 ∂P) ≤ 3/(2*δ/9)^2*dist s t^2 := by
  intro P
  let a := 2*δ/9
  let c := Real.sqrt (W/(ℓ : ℝ))
  let T := quadraticRingInterpolatedPath ℓ c
  let μ := quadraticRingReferenceGaussian q W ℓ
  let w := quadraticRingCenteredPrefixWeight ℓ
  let u (i : Fin ℓ) := c*(w (t:ℝ) i-w (s:ℝ) i)
  let v : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 u
  let D : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ := innerSL ℝ v
  let G (f : C(unitInterval, ℝ)) := dist (f s) (f t)^4
  have ha : 0 < a := by unfold a; positivity
  have hL : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hc₂ : c^2 = W/(ℓ:ℝ) := Real.sq_sqrt (div_nonneg hW.le hL.le)
  have hG : Measurable G := by unfold G; fun_prop
  have hPath (x : EuclideanSpace ℝ (Fin ℓ)) : T x t-T x s = D x := by
    unfold T D
    rw [quadraticRingInterpolatedPath_apply,quadraticRingInterpolatedPath_apply,
      show (innerSL ℝ v) x = ⟪v,x⟫_ℝ from rfl,PiLp.inner_apply]
    simp only [v,RCLike.inner_apply,RCLike.conj_to_real]
    rw [← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change c*(x i*w (t:ℝ) i-x i*w (s:ℝ) i) = x i*u i
    unfold u
    ring
  have hEq : G ∘ T = fun x ↦ (D x)^4 := by
    funext x
    change dist (T x s) (T x t)^4 = _
    rw [dist_comm,Real.dist_eq,hPath,show (4:ℕ) = 2*2 from rfl,pow_mul,pow_mul,sq_abs]
  let _ : IsGaussian μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  have hLaw : HasGaussianLaw (fun x ↦ D x) μ := (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun D
  have hMean : (∫ x, D x ∂μ) = 0 := by
    rw [show (∫ x, D x ∂μ) = D (∫ x, x ∂μ) from D.integral_comp_comm IsGaussian.integrable_id]
    have hμ : (∫ x, x ∂μ) = 0 := by unfold μ quadraticRingReferenceGaussian; exact integral_id_multivariateGaussian
    rw [hμ,map_zero]
  have hVV : variance (fun x ↦ D x) μ ≤ dist s t/a := by
    let K : Matrix (Fin ℓ) (Fin ℓ) ℝ := W⁻¹ • (flatScorePrecision q ℓ)⁻¹
    have hK : K.PosSemidef := (posDef_flatScorePrecision hq hδ hδ' hBulk ℓ).inv.posSemidef.smul
      (inv_nonneg.mpr hW.le)
    have hVar : variance (fun x ↦ D x) μ = W⁻¹*(u ⬝ᵥ ((flatScorePrecision q ℓ)⁻¹ *ᵥ u)) := by
      rw [← covariance_self D.continuous.measurable.aemeasurable]
      change cov[fun x ↦ ⟪v,x⟫_ℝ,fun x ↦ ⟪v,x⟫_ℝ;multivariateGaussian 0 K] = _
      rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,covarianceBilin_multivariateGaussian hK]
      change u ⬝ᵥ ((W⁻¹ • (flatScorePrecision q ℓ)⁻¹) *ᵥ u) = _
      rw [Matrix.smul_mulVec,dotProduct_smul]
      rfl
    have hu : (∑ i, u i^2) ≤ W*dist s t := by
      simp only [u,mul_pow,← Finset.mul_sum,hc₂]
      refine (mul_le_mul_of_nonneg_left
        (sum_sq_sub_quadraticRingCenteredPrefixWeight_le ℓ s.property t.property)
        (div_nonneg hW.le hL.le)).trans_eq ?_
      rw [show dist s t = |(t:ℝ)-(s:ℝ)| by
        rw [dist_comm,Subtype.dist_eq,Real.dist_eq]]
      field_simp
    rw [hVar]
    have h := (dotProduct_flatScorePrecision_inv_mulVec_le hq hδ hδ' hBulk u).trans
      (div_le_div_of_nonneg_right hu ha.le)
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hW.le)).trans_eq ?_
    change W⁻¹ * (W*dist s t/a) = _
    field_simp [hW.ne',ha.ne']
  change Integrable G (μ.map T) ∧ (∫ f, G f ∂μ.map T) ≤ _
  constructor
  · rw [integrable_map_measure hG.aestronglyMeasurable T.continuous.measurable.aemeasurable,hEq]
    exact integrable_four_of_hasGaussianLaw hLaw
  · rw [integral_map T.continuous.measurable.aemeasurable hG.aestronglyMeasurable]
    change (∫ x, (G ∘ T) x ∂μ) ≤ _
    rw [hEq,integral_four_of_hasGaussianLaw_mean_zero hLaw hMean]
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (variance_nonneg _ _) hVV 2) (show 0 ≤ (3:ℝ) by norm_num)
    exact h.trans_eq (by change 3*(dist s t/a)^2 = 3/a^2*dist s t^2; rw [div_pow]; ring)

theorem isTightMeasureSet_quadraticRingInterpolatedPathLaw {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) :
    IsTightMeasureSet (range fun n ↦ (quadraticRingInterpolatedPathLaw q (W n) (L n) :
      Measure C(unitInterval, ℝ))) := by
  let P (n : ℕ) := quadraticRingInterpolatedPathLaw q (W n) (L n)
  apply isTightMeasureSet_range_of_fourth_bound P (B:=3/(2*δ/9)^2) (by positivity)
  · intro n
    let T := quadraticRingInterpolatedPath (L n) (Real.sqrt (W n/(L n:ℝ)))
    change ∀ᵐ f ∂(quadraticRingReferenceGaussian q (W n) (L n)).map T, f 0 = 0
    have hEval : Measurable (fun f : C(unitInterval, ℝ) ↦ f 0) :=
      (continuous_eval_const (0:unitInterval)).measurable
    apply (ae_map_iff T.continuous.measurable.aemeasurable
      (measurableSet_eq_fun hEval measurable_const)).mpr
    exact ae_of_all _ fun x ↦ quadraticRingInterpolatedPath_zero _ x
  · exact fun n ↦ fourth_increment_quadraticRingInterpolatedPathLaw hq hδ hδ' hBulk (hW n) (hL n)

end NHBandPoisson
