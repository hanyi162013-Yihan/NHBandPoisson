module

public import NHBandPoisson.GinibreFrameGreedyTransferTail
public import NHBandPoisson.GinibreFrameNormalizedQuartic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! A single choice of greedy threshold gives all fixed exponential moments
of the interval count squared and the scaled frame quartic. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 3600000 in
theorem exists_ginibreFrameGreedyQuartic_exp_moments
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ τ : ℝ, 0<τ ∧ ∀ {A B : ℝ}, 0≤A → 0≤B →
      ∃ W₀ : ℕ, ∃ ε₀ η : ℝ, ∃ D : ℝ≥0∞,
        0<ε₀ ∧ 0<η ∧ D≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W → (l+1:ℝ)/W≤η →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ →
        (∫⁻ x : X[k,l] in ginibreFrameClippingBox ε, ENNReal.ofReal (Real.exp
            (A*(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)^2+
             B*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
          ∂ginibreFrameNormalizedTrueTangentMeasure k l W q)≤D := by
  obtain ⟨W₁,ε₁,η₁,τ,b,C,hε₁,hη₁,hτ,hb,hC,Htail⟩ :=
    exists_ginibreFrameTangentGreedyIntervalCount_tail hδ hδ' k
  refine ⟨τ,hτ,?_⟩
  intro A B hA hB
  obtain ⟨W₂,η₂,hη₂,Hmass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  obtain ⟨W₃,η₃,ε₃,C₃,hη₃,hε₃,hC₃,Hquartic⟩ :=
    exists_lintegral_ginibreFrameNormalizedClosedQuartic_exp_le hδ hδ' k (show 0≤2*B by positivity)
  obtain ⟨C₄,hC₄,Hcount⟩ := exists_lintegral_exp_sq_count_le (show 0≤2*A by positivity) hC
  let T := 1/(b*(4*A+1))
  let D := C₄^(1/2:ℝ)*(ENNReal.ofReal C₃)^(1/2:ℝ)
  have hT : 0<T := by unfold T; positivity
  have hD : D≠⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₄)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  refine ⟨max W₁ (max W₂ W₃),min ε₁ ε₃,min η₁ (min η₂ (min η₃ T)),D,
    lt_min hε₁ hε₃,lt_min hη₁ (lt_min hη₂ (lt_min hη₃ hT)),hD,?_⟩
  intro l W hL hW₀ hW hh q ε hq hBulk hε hCut
  let h := (l+1:ℝ)/W
  let S := ginibreFrameClippingBox (k:=k) (n:=l) ε
  let μ₀ := ginibreFrameNormalizedTrueTangentMeasure k l W q
  let μ := μ₀.restrict S
  let j := ginibreFrameTangentGreedyIntervalCount (k:=k) (n:=l) τ
  let Q (x : X[k,l]) := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let f (x : X[k,l]) := ENNReal.ofReal (Real.exp (A*(j x:ℝ)^2))
  let g (x : X[k,l]) := ENNReal.ofReal (Real.exp (B*(W:ℝ)*Q x))
  have hw₁ := (le_max_left W₁ (max W₂ W₃)).trans hW₀
  have hw₂ := ((le_max_left W₂ W₃).trans (le_max_right W₁ _)).trans hW₀
  have hw₃ := ((le_max_right W₂ W₃).trans (le_max_right W₁ _)).trans hW₀
  have ht₁ : h≤η₁ := hh.trans (min_le_left _ _)
  have ht₂ : h≤η₂ := (hh.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ht₃ : h≤η₃ := ((hh.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ht₄ : h≤T := ((hh.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨hLo,hTop⟩ := Hmass hL hw₂ hW ht₂ hq hBulk
  letI : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure
      (ne_of_gt ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le hLo)) hTop
  have hμ : μ Set.univ≤1 := by change (μ₀.restrict S) Set.univ≤_; rw [Measure.restrict_apply_univ]; exact prob_le_one
  have hj : Measurable j := measurable_ginibreFrameTangentGreedyIntervalCount τ
  have hQ : Measurable Q := measurable_ginibreFrameFieldQuartic.comp measurable_ginibreFrameClosedTangentField
  have hf : Measurable f := (Real.continuous_exp.measurable.comp
    ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp hj |>.pow_const 2 |>.const_mul A)).ennreal_ofReal
  have hg : Measurable g := (Real.continuous_exp.measurable.comp (hQ.const_mul _)).ennreal_ofReal
  have hb₀ : 0<b*h := by unfold h; positivity
  have hRate : 2*(2*A)+1≤1/(b*h) := by
    apply (le_div_iff₀ hb₀).mpr
    have ht := (le_div_iff₀ (show 0<b*(4*A+1) by positivity)).mp ht₄
    nlinarith only [ht]
  have hf₂ : (∫⁻ x, f x ^ 2 ∂μ)≤C₄ := by
    have hc := Hcount μ hμ j hj hRate (fun n ↦ by
      have ht := Htail hL hw₁ hW hq hBulk hε (hCut.trans (min_le_left _ _)) ht₁ n
      exact ht.trans_eq (by congr 3; ring))
    refine (lintegral_congr (fun x ↦ ?_)).trans_le hc
    unfold f
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  have hg₂ : (∫⁻ x, g x ^ 2 ∂μ)≤ENNReal.ofReal C₃ := by
    refine (lintegral_congr (fun x ↦ ?_)).trans_le
      (Hquartic hL hw₃ hW ht₃ hq hBulk hε (hCut.trans (min_le_right _ _)))
    unfold g Q
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hConj : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hConj hf.aemeasurable hg.aemeasurable
  have hI : (∫⁻ x, f x*g x ∂μ)≤(∫⁻ x, f x ^ 2 ∂μ)^(1/2:ℝ)*(∫⁻ x, g x ^ 2 ∂μ)^(1/2:ℝ) := by
    simpa only [Pi.mul_apply,← one_div,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using hCS
  refine (lintegral_congr (fun x ↦ ?_)).trans_le (hI.trans ?_)
  · unfold f g Q
    rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · exact mul_le_mul' (ENNReal.rpow_le_rpow hf₂ (by norm_num)) (ENNReal.rpow_le_rpow hg₂ (by norm_num))

end NHBandPoisson
