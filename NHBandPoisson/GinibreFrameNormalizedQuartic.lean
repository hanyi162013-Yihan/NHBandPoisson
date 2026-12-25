module

public import NHBandPoisson.GinibreFrameQuarticExponential
public import NHBandPoisson.GinibreFrameClosedQuarticMoments
public import NHBandPoisson.GinibreFrameTrueTangentMeasure

/-! Quartic moments under the normalized true positive-frame law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem exists_lintegral_ginibreFrameNormalizedClosedQuartic_exp_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {A : ℝ} (hA : 0≤A) :
    ∃ W₀ : ℕ, ∃ η ε₀ C : ℝ, 0<η ∧ 0<ε₀ ∧ 0<C ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W → ((n+1:ℝ)/W)≤η →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ →
        (∫⁻ x in ginibreFrameClippingBox ε,
          ENNReal.ofReal (Real.exp (A*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
            ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤ENNReal.ofReal C := by
  obtain ⟨W₀,a,ha,hMass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  obtain ⟨ε₀,C,hε₀,hC,hExp⟩ := exists_lintegral_ginibreFrameClosedQuartic_exp_le hδ hδ' k hA
  refine ⟨W₀,min a 1,ε₀,2*C,lt_min ha zero_lt_one,hε₀,by positivity,?_⟩
  intro n W hL hWidth hW hh q ε hq hBulk hε hCut
  have hMeas : Measurable (fun x : GinibreHermitianComponent (k+1) → RingIncrements (n+1) ↦
      ENNReal.ofReal (Real.exp (A*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))) :=
    (Real.continuous_exp.measurable.comp ((measurable_ginibreFrameFieldQuartic.comp
      measurable_ginibreFrameClosedTangentField).const_mul _)).ennreal_ofReal
  have h := hMass hL hWidth hW (hh.trans (min_le_left _ _)) hq hBulk
  have hTwo := (ENNReal.inv_le_inv.mpr h.1).trans_eq (inv_inv _)
  rw [setLIntegral_ginibreFrameNormalizedTrueTangentMeasure W q
    (measurableSet_ginibreFrameClippingBox ε) hMeas,ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul' hTwo (hExp hL hq hBulk hW hε hCut (hh.trans (min_le_right _ _)))

set_option maxHeartbeats 5000000 in
theorem exists_lintegral_ginibreFrameClosedQuartic_scaled_pow_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n W : ℕ}, 3≤n+1 → 0<W → ((n+1:ℝ)/W)≤1 →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ →
        let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
        (∫⁻ x in ginibreFrameClippingBox ε,
          ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x) *
            ENNReal.ofReal (((W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))^(p+1))
            ∂μ) ≤ ENNReal.ofReal (C*((n+1:ℝ)/W)^(p+1)) := by
  obtain ⟨a,A,ha,hA,hClosed⟩ :=
    exists_integral_pow_ginibreFrameScaledSmoothClosedLikelihood_le hδ hδ' k 2 1
  obtain ⟨B,hB,hQuartic⟩ :=
    exists_integral_ginibreFrameClippedClosedQuartic_pow_le hδ hδ' k (2*p+1)
  obtain ⟨c,_,hc,_,hGrad⟩ := exists_ginibreFrameCoordinateClippedGradient (k:=k)
  let C := Real.sqrt A*Real.sqrt B
  refine ⟨min a (min c 1),C,lt_min ha (lt_min hc zero_lt_one),by unfold C; positivity,?_⟩
  intro n W hL hW hh q ε hq hBulk hε hCut μ
  let U := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
  let V := ginibreFrameClippingBox (k:=k) (n:=n) ε
  let Q (x : U) := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let f (x : U) := ginibreFrameSmoothClosedLikelihood ε q W x
  let g := V.indicator (fun x : U ↦ ((W:ℝ)*Q x)^(p+1))
  let h := (n+1:ℝ)/W
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  let b : GinibreFrameBulkParameters δ := ⟨n,q,W,hq,hBulk,hW',hh⟩
  have hV : MeasurableSet V := measurableSet_ginibreFrameClippingBox ε
  have hGrad' := hGrad hq (hBulk.trans (sub_le_self 1 hδ.le)) hε
    (hCut.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hfM : Measurable f := measurable_ginibreFrameSmoothClosedLikelihood W hGrad'.1
  have hgM : Measurable g := (((measurable_ginibreFrameFieldQuartic.comp
    measurable_ginibreFrameClosedTangentField).const_mul (W:ℝ)).pow_const (p+1)).indicator hV
  have hF := hClosed hL hq hBulk hW' hε (hCut.trans (min_le_left _ _)) hh
  have hfI : Integrable (fun x ↦ (f x)^2) μ := by
    simpa only [f,ginibreFrameScaledSmoothClosedLikelihood_one] using hF.1
  have hfMean : (∫ x, (f x)^2 ∂μ)≤A := by
    simpa only [f,ginibreFrameScaledSmoothClosedLikelihood_one] using hF.2
  have hQ := hQuartic b hε (hCut.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let F := V.indicator (fun x : U ↦ (Q x)^(2*p+1+1))
  have he (x : U) : (g x)^2=(W:ℝ)^(2*p+1+1)*F x := by
    by_cases hx : x∈V
    · simp only [g,F,Set.indicator_of_mem hx,← pow_mul,mul_pow]
      rw [show (p+1)*2=2*p+1+1 by omega]
    · simp [g,F,Set.indicator_of_notMem hx]
  have hgI : Integrable (fun x ↦ (g x)^2) μ := by
    simp_rw [he]
    exact hQ.1.const_mul _
  have hgMean : (∫ x, (g x)^2 ∂μ)≤B*h^(2*p+1+1) := by
    simp_rw [he]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hQ.2 (by positivity)).trans_eq ?_
    change (W:ℝ)^(2*p+1+1)*(B*((n+1:ℝ)/(W:ℝ)^2)^(2*p+1+1))=B*h^(2*p+1+1)
    have he' : (W:ℝ)*((n+1:ℝ)/(W:ℝ)^2)=h := by unfold h; field_simp
    rw [mul_left_comm,← mul_pow,he']
  have hf := (memLp_two_iff_integrable_sq hfM.aestronglyMeasurable).mpr hfI
  have hg := (memLp_two_iff_integrable_sq hgM.aestronglyMeasurable).mpr hgI
  have hfg : Integrable (fun x ↦ f x*g x) μ := hf.integrable_mul hg
  have hf₀ (x : U) : 0≤f x := (ginibreFrameSmoothClosedLikelihood_pos _ _ _ _).le
  have hg₀ (x : U) : 0≤g x := by
    unfold g
    by_cases hx : x∈V
    · rw [Set.indicator_of_mem hx]
      exact pow_nonneg (mul_nonneg hW'.le (ginibreFrameFieldQuartic_nonneg _)) _
    · rw [Set.indicator_of_notMem hx]
  have hMean : (∫ x, f x*g x ∂μ)≤C*h^(p+1) := by
    have hCS := integral_mul_norm_le_sqrt_integral_sq hf hg
    simp_rw [fun x ↦ Real.norm_of_nonneg (hf₀ x),fun x ↦ Real.norm_of_nonneg (hg₀ x)] at hCS
    refine hCS.trans ((mul_le_mul (Real.sqrt_le_sqrt hfMean) (Real.sqrt_le_sqrt hgMean)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    have hH : 0≤h := by unfold h; positivity
    rw [Real.sqrt_mul hB.le,show 2*p+1+1=(p+1)*2 by omega,pow_mul,Real.sqrt_sq (pow_nonneg hH _)]
    unfold C
    ring
  have hPoint (x : U) (hx : x∈V) :
      ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x) *
        ENNReal.ofReal (((W:ℝ)*Q x)^(p+1))=ENNReal.ofReal (f x*g x) := by
    rw [ginibreFrameClosedLikelihood_eq_smooth_of_box W x hx,ENNReal.ofReal_mul (hf₀ x)]
    simp only [g,Set.indicator_of_mem hx]
    rfl
  change (∫⁻ x in V, ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates x) *
    ENNReal.ofReal (((W:ℝ)*Q x)^(p+1)) ∂μ) ≤ _
  rw [setLIntegral_congr_fun hV hPoint]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hfg (ae_of_all _ fun x ↦ mul_nonneg (hf₀ x) (hg₀ x))]
  exact ENNReal.ofReal_le_ofReal hMean

theorem exists_lintegral_ginibreFrameNormalizedClosedQuartic_scaled_pow_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ W₀ : ℕ, ∃ η ε₀ C : ℝ, 0<η ∧ 0<ε₀ ∧ 0<C ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W → ((n+1:ℝ)/W)≤η →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ →
        (∫⁻ x in ginibreFrameClippingBox ε,
          ENNReal.ofReal (((W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))^(p+1))
            ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤
          ENNReal.ofReal (C*((n+1:ℝ)/W)^(p+1)) := by
  obtain ⟨W₀,a,ha,hMass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  obtain ⟨ε₀,C,hε₀,hC,hPow⟩ := exists_lintegral_ginibreFrameClosedQuartic_scaled_pow_le hδ hδ' k p
  refine ⟨W₀,min a 1,ε₀,2*C,lt_min ha zero_lt_one,hε₀,by positivity,?_⟩
  intro n W hL hWidth hW hh q ε hq hBulk hε hCut
  have hMeas : Measurable (fun x : GinibreHermitianComponent (k+1) → RingIncrements (n+1) ↦
      ENNReal.ofReal (((W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))^(p+1))) :=
    (((measurable_ginibreFrameFieldQuartic.comp
      measurable_ginibreFrameClosedTangentField).const_mul (W:ℝ)).pow_const (p+1)).ennreal_ofReal
  have h := hMass hL hWidth hW (hh.trans (min_le_left _ _)) hq hBulk
  have hTwo := (ENNReal.inv_le_inv.mpr h.1).trans_eq (inv_inv _)
  rw [setLIntegral_ginibreFrameNormalizedTrueTangentMeasure W q
    (measurableSet_ginibreFrameClippingBox ε) hMeas,mul_assoc,
    ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_ofNat]
  exact mul_le_mul' hTwo (hPow hL hW (hh.trans (min_le_right _ _)) hq hBulk hε hCut)

end NHBandPoisson
