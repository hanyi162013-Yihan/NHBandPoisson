module

public import NHBandPoisson.QuadraticRingPathGaussianTail
public import NHBandPoisson.QuadraticRingInterpolatedMarginals
public import NHBandPoisson.QuadraticFormInverseLower
public import NHBandPoisson.QuadraticOpenBulkInverseBoundary

/-! The finite Gaussian ring has a positive increment tail at the
square-root time scale for every nonzero grid lag up to half the ring. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Matrix ProbabilityTheory RealInnerProductSpace

namespace NHBandPoisson

theorem quadraticRingInterpolatedPathLaw_site_mean_zero (q W : ℝ) {L : ℕ} (j : Fin L) :
    (∫ f, f (quadraticRingSiteTime j) ∂(quadraticRingInterpolatedPathLaw q W L :
      Measure C(unitInterval, ℝ))) = 0 := by
  let T := quadraticRingInterpolatedPath L (Real.sqrt (W/(L:ℝ)))
  let μ := quadraticRingReferenceGaussian q W L
  let E : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (quadraticRingSiteTime j)
  let _ : IsGaussian μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  change (∫ f, E f ∂μ.map T) = 0
  rw [integral_map T.continuous.measurable.aemeasurable E.continuous.aestronglyMeasurable]
  change (∫ x, E.comp T (id x) ∂μ) = 0
  rw [(E.comp T).integral_comp_comm IsGaussian.integrable_id]
  simp only [id_eq]
  rw [show (∫ x, x ∂μ) = 0 from integral_id_multivariateGaussian,map_zero]

theorem quadraticRingInterpolatedPathLaw_site_variance_lower
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (hW : 0 < W) {L : ℕ} (j : Fin L) :
    let d := blockCoordinate j
    let μ := (quadraticRingInterpolatedPathLaw q W L : Measure C(unitInterval, ℝ))
    d*(1-d)/2 ≤ variance (fun f ↦ f (quadraticRingSiteTime j)) μ := by
  intro d μ
  let c := Real.sqrt (W/(L:ℝ))
  let T := quadraticRingInterpolatedPath L c
  let ν := quadraticRingReferenceGaussian q W L
  let E (f : C(unitInterval, ℝ)) := f (quadraticRingSiteTime j)
  let u := (centeredIndicatorDirection (prefixBonds j)).val
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr j.pos
  have hc : c^2 = W/(L:ℝ) := Real.sq_sqrt (div_nonneg hW.le hL.le)
  have hE : Measurable E := ContinuousMap.measurable_eval _
  have hEq : E ∘ T = fun x ↦ c*quadraticRingPrefix j x :=
    funext (quadraticRingInterpolatedPath_at_site c j)
  have hC := covariance_quadraticRingPrefix hq hδ hδ' hBulk hW j j
  have hM : Measurable (quadraticRingPrefix j) := by
    rw [funext (quadraticRingPrefix_eq_inner j)]
    fun_prop
  rw [covariance_self hM.aemeasurable] at hC
  have hv : variance E μ = ((L:ℝ)⁻¹)*(u ⬝ᵥ ((flatScorePrecision q L)⁻¹ *ᵥ u)) := by
    change variance E (ν.map T) = _
    rw [variance_map hE.aemeasurable T.continuous.measurable.aemeasurable,hEq,
      variance_const_mul,hc,hC]
    change W/(L:ℝ)*(W⁻¹*(u ⬝ᵥ ((flatScorePrecision q L)⁻¹ *ᵥ u))) = _
    field_simp [hW.ne',hL.ne']
  have hu : (∑ i, u i^2) = (j.val:ℝ)-(j.val:ℝ)^2/(L:ℝ) := by
    simpa only [u,pow_two,min_self] using dot_centeredPrefixDirections j j
  have hLo := inverse_quadratic_ge_of_quadratic_le
    (posDef_flatScorePrecision hq hδ hδ' hBulk L) (by norm_num : (0:ℝ) < 2)
    (flatScorePrecision_quadratic_le_two hq (hBulk.trans (sub_le_self _ hδ.le))) u
  change d*(1-d)/2 ≤ variance E μ
  rw [hv]
  calc
    _ = (L:ℝ)⁻¹*((∑ i, u i^2)/2) := by
      rw [hu]
      unfold d blockCoordinate
      field_simp [hL.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hLo (inv_nonneg.mpr hL.le)

theorem stdGaussian_Ioo_one_two_real_pos : 0 < (gaussianReal 0 1).real (Ioo (1:ℝ) 2) := by
  have h : gaussianReal 0 1 (Ioo (1:ℝ) 2) ≠ 0 := by
    intro h₀
    have he := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0) ≠ 0) h₀
    rw [Real.volume_Ioo] at he
    norm_num at he
  exact ENNReal.toReal_pos h (measure_ne_top _ _)

theorem stdGaussian_Ioo_one_two_real_le_quadraticRing_gridIncrement_tail
    {q W : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1-(1/2:ℝ)) (hW : 0 < W)
    {L : ℕ} (j : Fin L) (hj : 0 < j.val) (hHalf : blockCoordinate j ≤ 1/2) :
    (gaussianReal 0 1).real (Ioo (1:ℝ) 2) ≤
      (quadraticRingInterpolatedPathLaw q W L : Measure C(unitInterval, ℝ)).real
        {f | Real.sqrt (blockCoordinate j)/2 < |f (quadraticRingSiteTime j)-f 0|} := by
  let P := (quadraticRingInterpolatedPathLaw q W L : Measure C(unitInterval, ℝ))
  let d := blockCoordinate j
  let E : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (quadraticRingSiteTime j)
  let v := variance (fun f ↦ E f) P
  let c := Real.sqrt v
  let _ : IsGaussian P := by
    let T := quadraticRingInterpolatedPath L (Real.sqrt (W/(L:ℝ)))
    let μ := quadraticRingReferenceGaussian q W L
    let _ : IsGaussian μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
    change IsGaussian (μ.map T)
    infer_instance
  have hE : HasGaussianLaw (fun f ↦ E f) P := (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun E
  have hMean : (∫ f, E f ∂P) = 0 := quadraticRingInterpolatedPathLaw_site_mean_zero q W j
  have hd : 0 < d := div_pos (Nat.cast_pos.mpr hj) (Nat.cast_pos.mpr j.pos)
  have hv : d/4 ≤ v := by
    have h := quadraticRingInterpolatedPathLaw_site_variance_lower hq
      (by norm_num : (0:ℝ) < 1/2) (by norm_num) hBulk hW j
    have hHalf' : d ≤ 1/2 := hHalf
    change d*(1-d)/2 ≤ v at h
    nlinarith only [h,mul_nonneg hd.le (sub_nonneg.mpr hHalf')]
  have hv₀ : 0 < v := (div_pos hd (by norm_num)).trans_le hv
  have hc : 0 < c := Real.sqrt_pos.mpr hv₀
  have hdv : Real.sqrt d/2 ≤ c := by
    have h := Real.sqrt_le_sqrt hv
    rwa [Real.sqrt_div hd.le,show Real.sqrt 4 = 2 by norm_num] at h
  have hMap : P.map (fun f ↦ E f) = (gaussianReal 0 1).map (fun x : ℝ ↦ c*x) := by
    rw [hE.map_eq_gaussianReal,hMean,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    apply Subtype.ext
    change (v.toNNReal:ℝ) = c^2
    rw [Real.coe_toNNReal _ hv₀.le,Real.sq_sqrt hv₀.le]
  have hPos : ∀ᵐ f ∂P, f 0 = 0 := ae_quadraticRingInterpolatedPathLaw_at_zero q W L
  let S : Set ℝ := {x | Real.sqrt d/2 < |x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hm : Measurable (fun x : ℝ ↦ c*x) := (continuous_const.mul continuous_id).measurable
  calc
    _ ≤ (gaussianReal 0 1).real ((fun x : ℝ ↦ c*x) ⁻¹' S) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      change Real.sqrt d/2 < |c*x|
      rw [abs_of_pos (mul_pos hc (zero_lt_one.trans hx.1))]
      exact hdv.trans_lt (by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.1 hc)
    _ = (P.map (fun f ↦ E f)).real S := by rw [hMap,map_measureReal_apply hm hS]
    _ = _ := by
      rw [map_measureReal_apply E.continuous.measurable hS]
      apply measureReal_congr
      filter_upwards [hPos] with f hf
      apply propext
      change Real.sqrt d/2 < |E f| ↔ Real.sqrt d/2 < |f (quadraticRingSiteTime j)-f 0|
      rw [hf,sub_zero]
      rfl

end NHBandPoisson
