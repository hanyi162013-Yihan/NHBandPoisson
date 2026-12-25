module

public import NHBandPoisson.OriginDensityProfile
public import NHBandPoisson.GibbsTiltedIncrementBound
public import NHBandPoisson.RingProfileExponentialMoment

/-! The zero-energy profile has an exponential maximum-increment moment
tending to one whenever the logarithm of the matrix size is sublinear in
the width. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1400000 in
theorem eventually_originRingWeightedDensity_exp_le
    {ι : Type*} {l : Filter ι} (n k : ι → ℕ)
    (hW : Tendsto (fun a ↦ n a+2) l atTop) (hL : ∀ᶠ a in l,4≤k a+1)
    (hLog : Tendsto (fun a ↦ Real.log ((((n a+2)*(k a+1):ℕ):ℝ))/((n a+2:ℕ):ℝ)) l (𝓝 0))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ a in l,
      originRingWeightedDensity ((0,0) : Site (n a+2) (k a+1))
        (fun v ↦ ENNReal.ofReal (Real.exp (maxRingLogMassIncrement v)))≤
      ENNReal.ofReal (1+ε)*ringKacRiceDensity ((0,0) : Site (n a+2) (k a+1)) 0 := by
  let δ : ℝ := 1/2
  have hδ : 0<δ := by norm_num [δ]
  have hδ' : δ<1 := by norm_num [δ]
  obtain ⟨η₀,L,P,W₀,hη₀,hL₀,hP,hPref⟩ := polynomialRingPrefactorComparison_allLengths δ hδ hδ'
  let η := min η₀ (Real.log (1+ε/2))
  have hη : 0<η := lt_min hη₀ (Real.log_pos (by linarith))
  have hηle : η≤η₀ := min_le_left _ _
  have hSmallExp : Real.exp η < 1+ε := by
    have h := Real.exp_le_exp.mpr (min_le_right η₀ (Real.log (1+ε/2)))
    rw [Real.exp_log (by linarith : 0<1+ε/2)] at h
    linarith only [h,hε]
  let W (a : ι) : ℝ := ((n a+2:ℕ):ℝ)
  let N (a : ι) : ℝ := (((n a+2)*(k a+1):ℕ):ℝ)
  have hWR : Tendsto W l atTop := tendsto_natCast_atTop_atTop.comp hW
  have hNR : Tendsto N l atTop := by
    refine tendsto_atTop.mpr fun R ↦ (tendsto_atTop.mp hWR R).mono ?_
    intro a ha
    refine ha.trans ?_
    unfold W N
    exact_mod_cast (Nat.le_mul_of_pos_right (n a+2) (by omega : 0<k a+1))
  have hWi : Tendsto (fun a ↦ (W a)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hWR
  have hNi : Tendsto (fun a ↦ (N a)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hNR
  have hRad : Tendsto (fun a ↦ gibbsIncrementRadius δ (W a) (L+1) ((2*P+4)*Real.log (N a))) l (𝓝 0) := by
    have h₁ : Tendsto (fun a ↦ 2*(L+1)/W a) l (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using hWi.const_mul (2*(L+1))
    have h₂ : Tendsto (fun a ↦ 28*((2*P+4)*Real.log (N a))/W a) l (𝓝 0) := by
      simpa only [N,W,mul_assoc,mul_div_assoc,mul_zero] using hLog.const_mul (28*(2*P+4))
    have h₃ := (Real.continuous_sqrt.tendsto (0:ℝ)).comp h₂
    have h₄ := (h₁.add (by simpa only [Function.comp_def,Real.sqrt_zero] using h₃)).const_mul (1000:ℝ)
    simpa only [gibbsIncrementRadius,add_zero,mul_zero,zero_div] using h₄.div_const δ
  have hr : ∀ᶠ a in l, gibbsIncrementRadius δ (W a) (L+1) ((2*P+4)*Real.log (N a))≤min η 1 :=
    ((tendsto_order.mp hRad).2 _ (lt_min hη zero_lt_one)).mono fun _ h ↦ h.le
  have hFactor : Tendsto (fun a ↦ Real.exp η/(1-4/(N a)^3)) l (𝓝 (Real.exp η)) := by
    have hPow := (hNi.pow 3).const_mul (4:ℝ)
    have hθ : Tendsto (fun a ↦ 4/(N a)^3) l (𝓝 0) := by
      simpa only [inv_pow,div_eq_mul_inv,zero_pow (by decide : (3:ℕ)≠0),mul_zero] using hPow
    have hDen := hθ.const_sub (1:ℝ)
    change Tendsto ((fun _ : ι ↦ Real.exp η)/(fun a ↦ 1-4/(N a)^3)) l (𝓝 (Real.exp η))
    simpa only [sub_zero,div_one] using (tendsto_const_nhds (x := Real.exp η)).div hDen (by simp)
  have hUpper : ∀ᶠ a in l, Real.exp η/(1-4/(N a)^3)≤1+ε :=
    ((tendsto_order.mp hFactor).2 _ hSmallExp).mono fun _ h ↦ h.le
  have hGap : ∀ᶠ a in l, L+1<W a/2 :=
    (tendsto_atTop.mp hWR (2*(L+1)+1)).mono fun _ h ↦ by linarith
  filter_upwards [hL,hr,hUpper,hGap,tendsto_atTop.mp hW (max W₀ 4)] with a hLen hRadAt hUpperAt hGapAt hWidth
  let m := n a
  let p := k a
  let i : Site (m+2) (p+1) := (0,0)
  let E (y : RingIncrements (p+1)) := ENNReal.ofReal (Real.exp ‖y.val‖)
  have hE : Measurable E := ENNReal.measurable_ofReal.comp measurable_subtype_coe.norm.exp
  have h₀ : (0:ℂ)∈bulk δ := by change ‖(0:ℂ)‖^2≤1-δ; norm_num [δ]
  obtain ⟨H,hH,hLip,hFG,hGF⟩ := hPref m p ((le_max_left _ _).trans hWidth) hLen 0 h₀
  have hMoment :
      (∫⁻ y, E y*ringProfileWeight m p 0 y ∂pinnedIncrementMeasure p)≤
        ENNReal.ofReal (Real.exp η/(1-4/(N a)^3))*
          ∫⁻ y, ringProfileWeight m p 0 y ∂pinnedIncrementMeasure p := by
    apply lintegral_expNorm_le_of_gibbsComparison_sharp ((le_max_right _ _).trans hWidth) hLen
      hδ hδ'.le (sq_nonneg ‖(0:ℂ)‖) h₀ hη.le hL₀ hP hGapAt hRadAt hH
      (measurable_ringProfileWeight m p 0) hLip
    · intro y
      unfold ringProfileWeight gibbsWeight
      rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine (mul_le_mul' le_rfl (hFG y)).trans_eq ?_
      ac_rfl
    · intro y hy
      have hy₀ : y∈incrementCube (p+1) η₀ := fun b ↦ (hy b).trans hηle
      unfold ringProfileWeight gibbsWeight
      rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine (mul_le_mul' le_rfl (hGF y hy₀)).trans_eq ?_
      ac_rfl
  let C := ((((m+2)*(p+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth (m+1) p*profileSpectralWeight m p 0)
  rw [← originRingWeightedDensity_one i]
  have hNorm : (fun v : BandVector (m+2) (p+1) ↦ ENNReal.ofReal (Real.exp (maxRingLogMassIncrement v)))=
      fun v ↦ E (pinnedIncrementEquiv p (logMassProfile v)) := by
    funext v
    rw [maxRingLogMassIncrement_eq_profile m p]
  rw [hNorm,originRingWeightedDensity_increments m p hLen hE,
    originRingWeightedDensity_increments m p hLen (measurable_const (a := (1:ℝ≥0∞)))]
  simp only [mul_one]
  change C*(∫⁻ y, ringProfileWeight m p 0 y*E y ∂pinnedIncrementMeasure p)≤_
  simp_rw [mul_comm (ringProfileWeight m p 0 _) (E _)]
  refine (mul_le_mul' (a := C) le_rfl (hMoment.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal hUpperAt) le_rfl))).trans_eq ?_
  unfold C
  ac_rfl

end NHBandPoisson
