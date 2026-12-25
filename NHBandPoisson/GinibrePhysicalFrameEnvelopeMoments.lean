module

public import NHBandPoisson.GinibrePhysicalFrameHeight
public import NHBandPoisson.GinibreGreedyQuarticMoments
public import NHBandPoisson.GinibreFramePhysicalJacobianMoments
public import NHBandPoisson.GinibreScalarMomentJoin

/-! Uniform moments of the physical Jacobian and the height factor in
the integrated positive-grade estimate, with the greedy and quartic
exponential weights. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

def ginibrePhysicalSchurHeight {k l : ℕ} (x : X[k,l]) : ℝ :=
  Real.sqrt (k+1)*(1+(k+1:ℝ)*ginibreFrameActualPrefixDeviation x)^2

theorem ginibrePhysicalSchurHeight_pos {k l : ℕ} (x : X[k,l]) : 0<ginibrePhysicalSchurHeight x := by
  have := ginibreFrameActualPrefixDeviation_nonneg x
  unfold ginibrePhysicalSchurHeight
  positivity

def ginibrePhysicalSchurFrameEnvelope {k l : ℕ} (x : X[k,l]) : ℝ :=
  ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*
    (2*(ginibrePhysicalSchurHeight x)^2)^(Fintype.card (FlagLowerEntry (k+1)))

theorem measurable_ginibrePhysicalSchurFrameEnvelope (k l : ℕ) :
    Measurable (ginibrePhysicalSchurFrameEnvelope (k:=k) (l:=l)) := by
  unfold ginibrePhysicalSchurFrameEnvelope ginibrePhysicalSchurHeight
  exact (measurable_ginibreFramePhysicalJacobian.pow_const _).norm.mul
    ((((measurable_ginibreFrameActualPrefixDeviation.const_mul _).const_add _).pow_const _).const_mul _ |>.pow_const _
      |>.const_mul _ |>.pow_const _)

theorem exists_ginibrePhysicalSchurFrameEnvelope_le (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {l : ℕ} (x : X[k,l]),
      let p := (4*(k+1)+1)*(k+1)+4*Fintype.card (FlagLowerEntry (k+1))
      ginibrePhysicalSchurFrameEnvelope x≤
        C*(1+(k+1:ℝ)*ginibreFrameActualPrefixDeviation x)^p := by
  obtain ⟨C,hC,H⟩ := exists_norm_ginibreFramePhysicalJacobian_sub_one_le (k+1) (Nat.succ_pos k)
  let b := Fintype.card (FlagLowerEntry (k+1))
  refine ⟨(1+C)^(k+1)*(2*(k+1:ℝ))^b,by positivity,?_⟩
  intro l x p
  let t := (k+1:ℝ)*ginibreFrameActualPrefixDeviation x
  let d := 4*(k+1)
  have ht : 0≤t := mul_nonneg (by positivity) (ginibreFrameActualPrefixDeviation_nonneg _)
  have hLoc : ‖ginibreFramePhysicalJacobian x-1‖≤C*t*(1+t)^d := by
    simpa only [t,d,Nat.cast_succ] using H x
  have hP : 1≤(1+t)^(d+1) := one_le_pow₀ (by linarith only [ht])
  have hJ : ‖ginibreFramePhysicalJacobian x‖≤(1+C)*(1+t)^(d+1) := by
    have hN := norm_le_norm_sub_add (ginibreFramePhysicalJacobian x) (1:ℂ)
    rw [norm_one] at hN
    refine hN.trans ?_
    calc
      _ ≤ C*t*(1+t)^d+1 := add_le_add_left hLoc _
      _ ≤ C*(1+t)*(1+t)^d+(1+t)^(d+1) := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ht]) hC.le)
          (by positivity)) hP
      _ = _ := by rw [pow_succ]; ring
  have hH : (2*(ginibrePhysicalSchurHeight x)^2)^b=(2*(k+1:ℝ))^b*(1+t)^(4*b) := by
    change (2*(Real.sqrt (k+1:ℝ)*(1+t)^2)^2)^b=_
    have hs : (Real.sqrt (k+1:ℝ)*(1+t)^2)^2=(k+1:ℝ)*(1+t)^4 := by
      rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
    rw [hs,← mul_assoc,mul_pow,← pow_mul]
  unfold ginibrePhysicalSchurFrameEnvelope
  rw [norm_pow]
  change _*(2*(ginibrePhysicalSchurHeight x)^2)^b≤_
  rw [hH]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hJ _) (by positivity)).trans_eq ?_
  rw [mul_pow,← pow_mul]
  change _=(1+C)^(k+1)*(2*(k+1:ℝ))^b*(1+t)^((d+1)*(k+1)+4*b)
  rw [pow_add]
  ring

set_option maxHeartbeats 4300000 in
theorem exists_ginibrePhysicalSchurFrameEnvelope_moments
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ τ : ℝ, 0<τ ∧ ∀ (p : ℕ) {A B : ℝ}, 0≤A → 0≤B →
      ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
        ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W → (l+1:ℝ)/W≤η →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ →
        (∫⁻ x : X[k,l] in ginibreFrameClippingBox ε,
          ENNReal.ofReal ((ginibrePhysicalSchurFrameEnvelope x)^p*Real.exp
            (A*(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)^2+
                B*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
              ∂ginibreFrameNormalizedTrueTangentMeasure k l W q)≤C := by
  obtain ⟨τ,hτ,HExp⟩ := exists_ginibreFrameGreedyQuartic_exp_moments hδ hδ' k
  obtain ⟨C₀,hC₀,HPoly⟩ := exists_ginibrePhysicalSchurFrameEnvelope_le k
  refine ⟨τ,hτ,?_⟩
  intro p A B hA hB
  let n := (4*(k+1)+1)*(k+1)+4*Fintype.card (FlagLowerEntry (k+1))
  let m := n*(2*p)
  obtain ⟨W₁,ε₁,η₁,C₁,hε₁,hη₁,hC₁,H₁⟩ := HExp (show 0≤2*A by positivity) (show 0≤2*B by positivity)
  obtain ⟨W₂,ε₂,η₂,C₂,hε₂,hη₂,hC₂,H₂⟩ := exists_ginibreFrameRetained_prefixDeviation_moment hδ hδ' k m
  obtain ⟨W₃,η₃,hη₃,Hmass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  let D := ENNReal.ofReal (C₀^(2*p))*ENNReal.ofReal ((2:ℝ)^m)*(1+ENNReal.ofReal ((k+1:ℝ)^m)*C₂)
  let C := D^(1/2:ℝ)*C₁^(1/2:ℝ)
  have hD : D≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₂⟩)
  have hC : C≠⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₁)
  refine ⟨max W₁ (max W₂ W₃),min ε₁ ε₂,min η₁ (min η₂ (min η₃ 1)),C,
    lt_min hε₁ hε₂,lt_min hη₁ (lt_min hη₂ (lt_min hη₃ zero_lt_one)),hC,?_⟩
  intro l W hL hW₀ hW hh q ε hq hBulk hε hCut
  let μ₀ := ginibreFrameNormalizedTrueTangentMeasure k l W q
  let μ := μ₀.restrict (ginibreFrameClippingBox ε)
  let t (x : X[k,l]) := (k+1:ℝ)*ginibreFrameActualPrefixDeviation x
  let f (x : X[k,l]) := ENNReal.ofReal ((ginibrePhysicalSchurFrameEnvelope x)^p)
  let e (x : X[k,l]) := A*(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)^2+
    B*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let g (x : X[k,l]) := ENNReal.ofReal (Real.exp (e x))
  have ht (x : X[k,l]) : 0≤t x := mul_nonneg (by positivity) (ginibreFrameActualPrefixDeviation_nonneg _)
  have htm : Measurable t := measurable_ginibreFrameActualPrefixDeviation.const_mul _
  have hf : Measurable f := ((measurable_ginibrePhysicalSchurFrameEnvelope k l).pow_const _).ennreal_ofReal
  have hQ : Measurable (fun x : X[k,l] ↦ ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)) :=
    measurable_ginibreFrameFieldQuartic.comp measurable_ginibreFrameClosedTangentField
  have hj : Measurable (fun x : X[k,l] ↦ (ginibreFrameTangentGreedyIntervalCount τ x:ℝ)) :=
    (measurable_of_countable (fun j : ℕ ↦ (j:ℝ))).comp (measurable_ginibreFrameTangentGreedyIntervalCount τ)
  have hg : Measurable g := (Real.continuous_exp.measurable.comp
    ((hj.pow_const _).const_mul A |>.add (hQ.const_mul (B*(W:ℝ))))).ennreal_ofReal
  have hw₁ := (le_max_left W₁ (max W₂ W₃)).trans hW₀
  have hw₂ := ((le_max_left W₂ W₃).trans (le_max_right W₁ _)).trans hW₀
  have hw₃ := ((le_max_right W₂ W₃).trans (le_max_right W₁ _)).trans hW₀
  have hh₁ : (l+1:ℝ)/W≤η₁ := hh.trans (min_le_left _ _)
  have hh₂ : (l+1:ℝ)/W≤η₂ := (hh.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hh₃ : (l+1:ℝ)/W≤η₃ := ((hh.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hh₄ : (l+1:ℝ)/W≤1 := ((hh.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨hLo,hTop⟩ := Hmass hL hw₃ hW hh₃ hq hBulk
  let _ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure
      (ne_of_gt ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le hLo)) hTop
  have hμ : μ Set.univ≤1 := by change (μ₀.restrict _) Set.univ≤_; rw [Measure.restrict_apply_univ]; exact prob_le_one
  have hMoment := H₂ hL hw₂ hW hq hBulk hε (hCut.trans (min_le_right _ _)) hh₂
  have hSmall : ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m)≤1 := by
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr hh₄))
  have htM : (∫⁻ x, ENNReal.ofReal ((t x)^m) ∂μ)≤ENNReal.ofReal ((k+1:ℝ)^m)*C₂ := by
    simp_rw [t,mul_pow,ENNReal.ofReal_mul (by positivity : 0≤(k+1:ℝ)^m)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (hMoment.trans ((mul_le_mul' le_rfl hSmall).trans_eq (mul_one _)))
  have h1M : (∫⁻ x : X[k,l], ENNReal.ofReal ((1:ℝ)^m) ∂μ)≤1 := by
    simpa only [one_pow,ENNReal.ofReal_one,lintegral_const,one_mul] using hμ
  have hFM : (∫⁻ x, f x^2 ∂μ)≤D := by
    have hDom (x : X[k,l]) : f x^2≤ENNReal.ofReal (C₀^(2*p))*ENNReal.ofReal ((1+t x)^m) := by
      have h := pow_le_pow_left₀ (by unfold ginibrePhysicalSchurFrameEnvelope; positivity)
        (HPoly x) (2*p)
      unfold f
      rw [← ENNReal.ofReal_pow (by unfold ginibrePhysicalSchurFrameEnvelope; positivity),← pow_mul,
        mul_comm p 2,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact h.trans_eq (by rw [mul_pow,← pow_mul])
    refine (lintegral_mono hDom).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold D
    rw [mul_assoc]
    exact mul_le_mul' le_rfl ((lintegral_pow_add_ginibre_le μ (fun _ ↦ 1) t measurable_const htm
      (fun _ ↦ zero_le_one) ht m).trans (mul_le_mul' le_rfl (add_le_add h1M htM)))
  have hGM : (∫⁻ x, g x^2 ∂μ)≤C₁ := by
    refine (lintegral_congr (fun x ↦ ?_)).trans_le (H₁ hL hw₁ hW hh₁ hq hBulk hε (hCut.trans (min_le_left _ _)))
    unfold g e
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hCS : (∫⁻ x, f x*g x ∂μ)≤(∫⁻ x, f x^2 ∂μ)^(1/2:ℝ)*(∫⁻ x, g x^2 ∂μ)^(1/2:ℝ) := by
    have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
    simpa only [Pi.mul_apply,← one_div,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hf.aemeasurable hg.aemeasurable
  refine (lintegral_congr (fun x ↦ ?_)).trans_le (hCS.trans ?_)
  · unfold f g e
    rw [ENNReal.ofReal_mul (by unfold ginibrePhysicalSchurFrameEnvelope; positivity)]
  · exact mul_le_mul' (ENNReal.rpow_le_rpow hFM (by norm_num)) (ENNReal.rpow_le_rpow hGM (by norm_num))

end NHBandPoisson
