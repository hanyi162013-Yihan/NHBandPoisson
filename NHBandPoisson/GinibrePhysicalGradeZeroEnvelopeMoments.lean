module

public import NHBandPoisson.GinibrePhysicalGradeZeroEnvelope
public import NHBandPoisson.GinibrePhysicalGradeZeroTubeMass

/-! Fixed moments of the grade-zero majorant under the retained
positive-frame law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 5000000 in
theorem exists_lintegral_ginibrePhysicalSchurHeight_exp_moment
    {δ A : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) (hA : 0≤A) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
        (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=l) ε, ENNReal.ofReal
          ((2*(ginibrePhysicalSchurHeight x)^2)^p*
            Real.exp (A*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
          ∂ginibreFrameNormalizedTrueTangentMeasure k l W q)≤C := by
  obtain ⟨W₁,η₁,ε₁,C₁,hη₁,hε₁,hC₁,HExp⟩ :=
    exists_lintegral_ginibreFrameNormalizedClosedQuartic_exp_le hδ hδ' k
      (show 0≤2*A by positivity)
  let m := 8*p
  obtain ⟨W₂,ε₂,η₂,C₂,hε₂,hη₂,hC₂,HHeight⟩ :=
    exists_ginibreFrameRetained_prefixDeviation_moment hδ hδ' k m
  obtain ⟨W₃,η₃,hη₃,HMass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  let D := ENNReal.ofReal ((2*(k+1:ℝ))^(2*p))*ENNReal.ofReal ((2:ℝ)^m)*
    (1+ENNReal.ofReal ((k+1:ℝ)^m)*C₂)
  let C := D^(1/2:ℝ)*(ENNReal.ofReal C₁)^(1/2:ℝ)
  have hD : D≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₂⟩)
  have hC : C≠⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  refine ⟨max W₁ (max W₂ W₃),min ε₁ ε₂,min η₁ (min η₂ (min η₃ 1)),C,lt_min hε₁ hε₂,
    lt_min hη₁ (lt_min hη₂ (lt_min hη₃ zero_lt_one)),hC,?_⟩
  intro l W hL hW₀ hW q ε hq hBulk hε hCut hh
  let μ₀ := ginibreFrameNormalizedTrueTangentMeasure k l W q
  let μ := μ₀.restrict (ginibreFrameClippingBox ε)
  let t (x : X[k,l]) := (k+1:ℝ)*ginibreFrameActualPrefixDeviation x
  let u (x : X[k,l]) := A*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let f (x : X[k,l]) := ENNReal.ofReal ((2*(ginibrePhysicalSchurHeight x)^2)^p)
  let g (x : X[k,l]) := ENNReal.ofReal (Real.exp (u x))
  have ht (x : X[k,l]) : 0≤t x := mul_nonneg (by positivity) (ginibreFrameActualPrefixDeviation_nonneg _)
  have htM : Measurable t := measurable_ginibreFrameActualPrefixDeviation.const_mul _
  have hHeight : Measurable (ginibrePhysicalSchurHeight (k:=k) (l:=l)) := by
    unfold ginibrePhysicalSchurHeight
    exact ((((measurable_ginibreFrameActualPrefixDeviation.const_mul _).const_add _).pow_const _).const_mul _)
  have hf : Measurable f := (((hHeight.pow_const _).const_mul _).pow_const _).ennreal_ofReal
  have hu : Measurable u := (measurable_ginibreFrameFieldQuartic.comp
    measurable_ginibreFrameClosedTangentField).const_mul _
  have hg : Measurable g := (Real.continuous_exp.measurable.comp hu).ennreal_ofReal
  have hμb := HMass hL (((le_max_right W₂ W₃).trans (le_max_right W₁ _)).trans hW₀) hW
    (hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hq hBulk
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure
    (ne_of_gt ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le hμb.1)) hμb.2
  have hh₁ : (l+1:ℝ)/W≤1 := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hRate : ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m)≤1 :=
    ENNReal.ofReal_le_one.mpr (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hh₁))
  have hTM : (∫⁻ x, ENNReal.ofReal ((t x)^m) ∂μ)≤ENNReal.ofReal ((k+1:ℝ)^m)*C₂ := by
    simp_rw [t,mul_pow,ENNReal.ofReal_mul (by positivity : 0≤(k+1:ℝ)^m)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hBound := HHeight hL (((le_max_left W₂ W₃).trans (le_max_right W₁ _)).trans hW₀) hW hq hBulk hε
      (hCut.trans (min_le_right _ _)) (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact mul_le_mul' le_rfl (hBound.trans ((mul_le_mul' (le_rfl : C₂≤C₂) hRate).trans_eq (mul_one _)))
  have h1 : (∫⁻ _ : X[k,l], ENNReal.ofReal ((1:ℝ)^m) ∂μ)≤1 := by
    simp only [one_pow,ENNReal.ofReal_one,lintegral_const,one_mul,μ,Measure.restrict_apply_univ]
    exact prob_le_one
  have hFM : (∫⁻ x, f x^2 ∂μ)≤D := by
    have hExp (x : X[k,l]) : f x^2=
        ENNReal.ofReal ((2*(k+1:ℝ))^(2*p))*ENNReal.ofReal ((1+t x)^m) := by
      unfold f ginibrePhysicalSchurHeight
      rw [← ENNReal.ofReal_pow (by positivity),← pow_mul,mul_comm p 2,mul_pow (Real.sqrt (k+1)),
        Real.sq_sqrt (by positivity),← mul_assoc,mul_pow,← pow_mul]
      rw [← pow_mul,show 2*(2*(2*p))=m by unfold m; omega,← ENNReal.ofReal_mul (by positivity)]
    simp_rw [hExp]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold D
    rw [mul_assoc]
    exact mul_le_mul' le_rfl ((lintegral_pow_add_ginibre_le μ (fun _ ↦ 1) t measurable_const htM
      (fun _ ↦ zero_le_one) ht m).trans (mul_le_mul' le_rfl (add_le_add h1 hTM)))
  have hGM : (∫⁻ x, g x^2 ∂μ)≤ENNReal.ofReal C₁ := by
    refine (lintegral_congr (fun x ↦ ?_)).trans_le (HExp hL ((le_max_left _ _).trans hW₀) hW
      (hh.trans (min_le_left _ _)) hq hBulk hε (hCut.trans (min_le_left _ _)))
    unfold g u
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hCS : (∫⁻ x, f x*g x ∂μ)≤(∫⁻ x, f x^2 ∂μ)^(1/2:ℝ)*(∫⁻ x, g x^2 ∂μ)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,← one_div,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hf.aemeasurable hg.aemeasurable
  refine (lintegral_congr (fun x ↦ ?_)).trans_le
    (hCS.trans (mul_le_mul' (ENNReal.rpow_le_rpow hFM (by norm_num)) (ENNReal.rpow_le_rpow hGM (by norm_num))))
  unfold f g u
  rw [ENNReal.ofReal_mul (by positivity)]

end NHBandPoisson
