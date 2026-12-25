module

public import NHBandPoisson.CrossoverBridgeTwoSidedBarrier
public import NHBandPoisson.CrossoverRankOnePalmTailIntegral

/-! For each middle second mark, the expected normalized rank-one
Palm tail decays exponentially at the crossover time scale. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "π₀" => projIcc (0:ℝ) 1 zero_le_one

def crossoverAnchoredPalmDensity (T s : ℝ) (f : P) (x : ℝ) : ℝ :=
  Real.exp (f (π₀ x)-T*unitIntervalBridgeCovarianceKernel x s)

def crossoverAnchoredPalmTail (T s b : ℝ) (f : P) : ℝ :=
  (∫ x in Icc b (1-b), crossoverAnchoredPalmDensity T s f x) /
    (∫ x in Icc 0 1, crossoverAnchoredPalmDensity T s f x)

theorem continuous_crossoverAnchoredPalmDensity (T s : ℝ) :
    Continuous (fun p : P×ℝ ↦ crossoverAnchoredPalmDensity T s p.1 p.2) := by
  unfold crossoverAnchoredPalmDensity
  have hProj : Continuous π₀ := continuous_projIcc
  have hEval : Continuous (fun p : P×ℝ ↦ p.1 (π₀ p.2)) :=
    continuous_eval.comp (continuous_fst.prodMk (hProj.comp continuous_snd))
  exact Real.continuous_exp.comp (hEval.sub (continuous_const.mul
    (continuous_unitIntervalBridgeCovarianceKernel.comp (continuous_snd.prodMk continuous_const))))

theorem measurable_crossoverAnchoredPalmTail (T s b : ℝ) :
    Measurable (crossoverAnchoredPalmTail T s b) := by
  let F (p : P×ℝ) := crossoverAnchoredPalmDensity T s p.1 p.2
  have hF : Measurable F := (continuous_crossoverAnchoredPalmDensity T s).measurable
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν:=(volume : Measure ℝ).restrict (Icc b (1-b)))).measurable.div
    (hF.stronglyMeasurable.integral_prod_right'
      (ν:=(volume : Measure ℝ).restrict (Icc 0 1))).measurable

theorem crossoverAnchoredPalmTail_nonneg_le_one (T s : ℝ) {b : ℝ} (hb : 0≤b) (f : P) :
    0≤crossoverAnchoredPalmTail T s b f ∧ crossoverAnchoredPalmTail T s b f≤1 := by
  let g := crossoverAnchoredPalmDensity T s f
  have hg : Continuous g := (continuous_crossoverAnchoredPalmDensity T s).comp
    (continuous_const.prodMk continuous_id)
  have hpos (x : ℝ) : 0<g x := Real.exp_pos _
  have hNN : 0≤g := fun x ↦ (hpos x).le
  have hI : IntegrableOn g (Icc 0 1) := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hS : Function.support g=univ := by
    ext x
    simp [Function.mem_support,(hpos x).ne']
  have h0 : 0<∫ x in Icc (0:ℝ) 1,g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hNN) hI,hS,univ_inter,Real.volume_Icc]
    norm_num
  have hSub : Icc b (1-b) ⊆ Icc 0 1 := Icc_subset_Icc hb (by linarith)
  exact ⟨div_nonneg (integral_nonneg hNN) h0.le,
    (div_le_one h0).2 (setIntegral_mono_set hI (ae_of_all _ hNN) hSub.eventuallyLE)⟩

theorem exists_integral_crossoverAnchoredPalmTail_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T b s : ℝ}, 2≤T → 0≤b →
      1/4≤s → s≤3/4 →
      (∫ f : P,crossoverAnchoredPalmTail T s b f
        ∂(crossoverBrownianBridgePathLaw T:Measure P)) ≤ C*Real.exp (-c*T*b) := by
  obtain ⟨a,A,ha,hA,hB⟩ := exists_measureReal_crossoverBrownianBridge_twoSidedBarrier_le
  obtain ⟨d,D,hd,hD,hE⟩ := exists_measureReal_crossoverBrownianBridge_interval_norm_ge_le
  let c := min a (min (d/1024) (3/32))
  have hc : 0<c := lt_min ha (lt_min (by positivity) (by norm_num))
  let C := 16*Real.exp 1 + A + D + Real.exp c
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨c,C,hc,hC,?_⟩
  intro T b s hT hb hs₀ hs₁
  have hT₀ : 0<T := by linarith
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  let H := T*b
  let F := crossoverAnchoredPalmTail T s b
  have hF := measurable_crossoverAnchoredPalmTail T s b
  have hFbd (f : P) := crossoverAnchoredPalmTail_nonneg_le_one T s hb f
  have hI : Integrable F μ := (integrable_const (μ:=μ) (1:ℝ)).mono'
    hF.aestronglyMeasurable (ae_of_all _ fun f ↦ by rw [Real.norm_of_nonneg (hFbd f).1]; exact (hFbd f).2)
  by_cases hH : 1≤H
  swap
  · calc
      _ ≤ ∫ _ : P,(1:ℝ) ∂μ := integral_mono hI (integrable_const _) (fun f ↦ (hFbd f).2)
      _ = 1 := by simp [μ]
      _ = Real.exp c*Real.exp (-c) := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      _ ≤ C*Real.exp (-c*T*b) := by
        apply mul_le_mul _ _ (Real.exp_nonneg _) hC
        · dsimp [C]
          linarith [Real.exp_pos (1:ℝ)]
        · apply Real.exp_le_exp.mpr
          have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hH) hc.le
          dsimp [H] at hh
          linarith
  have hb₀ : 0<b := by
    by_contra h
    have hz : b=0 := le_antisymm (le_of_not_gt h) hb
    simp [H,hz] at hH
    linarith
  let t : unitInterval := ⟨T⁻¹,inv_nonneg.mpr hT₀.le,
    inv_le_one_of_one_le₀ (by linarith : 1≤T)⟩
  have ht : (0:unitInterval)<t := inv_pos.mpr hT₀
  let L : P→L[ℝ]P := crossoverRebasedIntervalPath 0 (crossoverAffineTime 0 t ht.le)
  let E : Set P := {f | H/32≤‖L f‖}
  let B := crossoverBrownianBridgeTwoSidedBarrierEvent T b
  let bad := B∪E
  have hBMeas : MeasurableSet B := (isClosed_crossoverBrownianBridgeBarrierEvent T b).measurableSet.union
    (crossoverBrownianBridgeReverse.continuous.measurable
      (isClosed_crossoverBrownianBridgeBarrierEvent T b).measurableSet)
  have hBadMeas : MeasurableSet bad := hBMeas.union
    (measurableSet_le measurable_const L.continuous.norm.measurable)
  let U := 16*Real.exp (1-3*H/32)
  have hU₀ : 0≤U := by dsimp [U]; positivity
  have hI₀ : ∀ᵐ f ∂μ,F f≤U+bad.indicator (1:P→ℝ) f := by
    filter_upwards [ae_crossoverBrownianBridgePathLaw_eval_zero hT₀.le,
      ae_crossoverBrownianBridgePathLaw_eval_one hT₀.le] with f hf₀ hf₁
    by_cases hf : f∈bad
    · simp only [indicator_of_mem hf,Pi.one_apply]
      linarith [(hFbd f).2]
    · rw [indicator_of_notMem hf,add_zero]
      have hBf : f∉B := fun hx ↦ hf (Or.inl hx)
      have hEf : f∉E := fun hx ↦ hf (Or.inr hx)
      have hUpper (x : ℝ) (hx : x∈Icc b (1-b)) : f (π₀ x)≤(T/8)*min x (1-x) := by
        have hP : x∈Icc (0:ℝ) 1 := ⟨hb.trans hx.1,hx.2.trans (by linarith)⟩
        have hx' : (π₀ x:ℝ)=x := congrArg Subtype.val (projIcc_of_mem zero_le_one hP)
        have hmin : b≤min x (1-x) := le_min hx.1 (by linarith [hx.2])
        have ha := crossoverBrownianBridge_le_of_notMem_twoSidedBarrier hf₀ hf₁ hBf (π₀ x)
          (by rwa [hx'])
        rwa [hx'] at ha
      have hLower (x : ℝ) (hx : x∈Icc (0:ℝ) T⁻¹) : -(H/32)≤f (π₀ x) := by
        have hP : x∈Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans t.property.2⟩
        have hx' : (π₀ x:ℝ)=x := congrArg Subtype.val (projIcc_of_mem zero_le_one hP)
        have hTX : x*T≤1 := by
          have hy := mul_le_mul_of_nonneg_right hx.2 hT₀.le
          rwa [inv_mul_cancel₀ hT₀.ne'] at hy
        let v : unitInterval := ⟨x*T,mul_nonneg hx.1 hT₀.le,hTX⟩
        have hv : crossoverAffineTime 0 t ht.le v=π₀ x := by
          apply Subtype.ext
          change (T⁻¹-0)*(x*T)+0=(π₀ x:ℝ)
          rw [sub_zero,add_zero,hx']
          field_simp
        have h := ContinuousMap.norm_coe_le_norm (L f) v
        change ‖f (crossoverAffineTime 0 t ht.le v)-f 0‖≤‖L f‖ at h
        rw [hv,hf₀,sub_zero,Real.norm_eq_abs] at h
        have hSmall : ‖L f‖<H/32 := lt_of_not_ge hEf
        linarith [neg_abs_le (f (π₀ x))]
      have h := crossoverRankOnePalm_tail_on_good_path (fun x ↦ f (π₀ x))
        (f.continuous.comp continuous_projIcc) (by linarith : 1≤T) hb hs₀ hs₁ hUpper hLower
      change F f ≤ _ at h
      simpa only [U,show 1+H/32-(T/8)*b=1-3*H/32 by dsimp [H]; ring] using h
  have hEbd : μ.real E ≤ D*Real.exp (-(d/1024)*H) := by
    have h := hE hT₀ 0 t ht (div_nonneg (show 0≤H by linarith) (by norm_num : (0:ℝ)≤32))
    change μ.real E ≤ D*Real.exp (-d*(H/32)^2/(T*(T⁻¹-0))) at h
    rw [sub_zero,mul_inv_cancel₀ hT₀.ne',div_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD)
    have hS := mul_nonneg (sub_nonneg.mpr hH) (show 0≤d*H by positivity)
    nlinarith
  have hBad : μ.real bad ≤ (A+D)*Real.exp (-c*H) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [add_mul]
    have ha' : c≤a := min_le_left _ _
    have hd' : c≤d/1024 := (min_le_right _ _).trans (min_le_left _ _)
    have hH₀ : 0≤H := by linarith
    have hExp (e : ℝ) (he : c≤e) : Real.exp (-e*H)≤Real.exp (-c*H) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) hH₀)
    have hb' := hB hT₀ hb₀ hH
    have hEq : -a*T*b=-a*H := by dsimp [H]; ring
    rw [hEq] at hb'
    exact add_le_add (hb'.trans (mul_le_mul_of_nonneg_left (hExp a ha') hA))
      (hEbd.trans (mul_le_mul_of_nonneg_left (hExp (d/1024) hd') hD))
  have hU : U ≤ (16*Real.exp 1)*Real.exp (-c*H) := by
    unfold U
    rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
    have hc' : c≤3/32 := (min_le_right _ _).trans (min_le_right _ _)
    gcongr
    have hh := mul_le_mul_of_nonneg_right hc' (show 0≤H by linarith)
    linarith
  calc
    _ ≤ ∫ f : P,U+bad.indicator (1:P→ℝ) f ∂μ :=
      integral_mono_ae hI ((integrable_const _).add ((integrable_const _).indicator hBadMeas)) hI₀
    _ = U+μ.real bad := by
      have hIndicator : Integrable (bad.indicator (1:P→ℝ)) μ :=
        (integrable_const (μ:=μ) (1:ℝ)).indicator hBadMeas
      rw [integral_add (integrable_const (μ:=μ) U) hIndicator,
        integral_indicator_one hBadMeas,integral_const]
      simp [μ]
    _ ≤ _ := by
      have h := add_le_add hU hBad
      rw [← add_mul] at h
      refine h.trans ?_
      change (16 * Real.exp 1 + (A+D)) * Real.exp (-c*H) ≤ C * Real.exp (-c*T*b)
      rw [show -c*T*b=(-c)*H by dsimp [H]; ring]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [Real.exp_pos c]) (Real.exp_nonneg _)

end NHBandPoisson
