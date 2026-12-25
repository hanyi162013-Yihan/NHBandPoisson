module

public import NHBandPoisson.CrossoverPositiveFrameWidthTilt
public import NHBandPoisson.GinibreRetainedReferenceBound

/-! The log determinant action per site contributes a vanishing
exponential correction under the true critical positive frame law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "H[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

theorem exists_critical_width_predecessor (l W : ℕ → ℕ) {τ : ℝ}
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    ∃ V : ℕ → ℕ, (∀ n, 0<V n) ∧ (∀ᶠ n in atTop, W n=V n+1) ∧
      Tendsto (fun n ↦ (V n:ℝ)) atTop atTop ∧
      Tendsto (fun n ↦ (l n+1:ℝ)/(V n:ℝ)) atTop (𝓝 τ) := by
  let V n := max 1 (W n-1)
  have hV n : 0<V n := zero_lt_one.trans_le (le_max_left _ _)
  have he : ∀ᶠ n in atTop, W n = V n+1 := by
    filter_upwards [hWide.eventually_ge_atTop 2] with n hn
    have hh : 2 ≤ W n := by exact_mod_cast hn
    dsimp [V]; omega
  have hVr : Tendsto (fun n ↦ (V n:ℝ)) atTop atTop := by
    apply (tendsto_atTop_add_const_right _ (-1:ℝ) hWide).congr'
    filter_upwards [he] with n h
    rw [h,Nat.cast_add,Nat.cast_one]
    ring
  have hRatioV : Tendsto (fun n ↦ (l n+1:ℝ)/(V n:ℝ)) atTop (𝓝 τ) := by
    have hfi : Tendsto (fun n ↦ 1+(V n:ℝ)⁻¹) atTop (𝓝 (1:ℝ)) := by
      simpa only [Function.comp_def,add_zero] using (tendsto_inv_atTop_zero.comp hVr).const_add 1
    apply (show Tendsto (fun n ↦ ((l n+1:ℝ)/(W n:ℝ))*(1+(V n:ℝ)⁻¹)) atTop (𝓝 τ) by
      simpa only [mul_one] using hRatio.mul hfi).congr'
    filter_upwards [he] with n hn
    rw [hn,Nat.cast_add,Nat.cast_one]
    have hp : (0:ℝ) < V n := by exact_mod_cast hV n
    field_simp
  exact ⟨V,hV,he,hVr,hRatioV⟩

theorem exists_eventually_lintegral_exp_crossoverPositivePhysicalFrameAction_le
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n in atTop,
      (∫⁻ x, ENNReal.ofReal (Real.exp (δ*crossoverPositivePhysicalFrameAction x))
        ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)) ≤ C := by
  obtain ⟨V,hV,he,hVr,hRatioV⟩ := exists_critical_width_predecessor l W hWide hRatio
  let m (n w : ℕ) := ginibreFrameTrueTangentMeasure k (l n) w (q n) univ
  obtain ⟨a,ha,hA⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q hq₀ hδ hδ' hq hBulk hQL
    l W hL hW hWide hτ hRatio
  obtain ⟨b,hb,hB⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q hq₀ hδ hδ' hq hBulk hQL
    l V hL hV hVr hτ hRatioV
  let E := ENNReal.ofReal (Real.exp ((k+1:ℝ)^2/2*(τ+1)))
  let P := (ENNReal.ofReal (a/2))⁻¹
  have hP : P ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (half_pos ha)).ne'
  refine ⟨E*P*ENNReal.ofReal (b+1),ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP)
      ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [he,hRatioV.eventually_le_const (lt_add_of_pos_right τ zero_lt_one),
    hA.eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff ha).mpr (half_lt_self ha)),
    hB.eventually_le_const ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < b+1)).mpr (lt_add_of_pos_right b zero_lt_one))]
    with n heN hR hLow hHigh
  rw [heN] at hLow ⊢
  have h := lintegral_exp_crossoverPositivePhysicalFrameAction_succ_width (k:=k) (l:=l n)
    (V n) (hq n) hδ hδ' (hBulk n) (hV n)
  apply h.trans
  apply mul_le_mul' _ hHigh
  apply mul_le_mul' _ (ENNReal.inv_le_inv.mpr hLow)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)).trans hR

/-- No loss in mean remains from the finite orbital factor
exp(action/(2L)). The same estimate applies to its excess on any
measurable set of frames. -/
theorem tendsto_lintegral_crossoverPositiveFrameAction_excess
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (crossoverPositivePhysicalFrameAction x/(2*(l n+1:ℝ)))-1)
      ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := exists_eventually_lintegral_exp_crossoverPositivePhysicalFrameAction_le k q hq₀
    hδ hδ' hq hBulk hQL l W hL hW hWide hτ hRatio
  let p n := (2*δ*(l n+1:ℝ))⁻¹
  have hDen : Tendsto (fun n ↦ 2*δ*(l n+1:ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hL)).const_mul_atTop (by positivity)
  have hP : Tendsto p atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hDen
  have hE : Tendsto (fun n ↦ ENNReal.ofReal (p n)*C) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_mul_const hC).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hP)
    simpa only [Function.comp_def,ENNReal.ofReal_zero,zero_mul] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE (.of_forall fun _ ↦ zero_le)
  filter_upwards [hB,hP.eventually_le_const zero_lt_one] with n hBnd hp
  let G := crossoverPositivePhysicalFrameAction (k:=k) (l:=l n)
  let μ := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)
  have hpn : 0 ≤ p n := by dsimp [p]; positivity
  have he (x : H[k,l n]) : Real.exp (G x/(2*(l n+1:ℝ)))-1 ≤ p n * Real.exp (δ*G x) := by
    have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (δ*G x)) (sub_nonneg.mpr hp) hpn (sub_add_cancel 1 (p n))
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
    rw [show p n*(δ*G x) = G x/(2*(l n+1:ℝ)) by dsimp [p]; field_simp] at h
    linarith only [h,hpn]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (p n)*ENNReal.ofReal (Real.exp (δ*G x)) ∂μ := by
      apply lintegral_mono
      intro x
      exact (ENNReal.ofReal_le_ofReal (he x)).trans_eq (ENNReal.ofReal_mul hpn)
    _ ≤ _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul' le_rfl hBnd

end NHBandPoisson
