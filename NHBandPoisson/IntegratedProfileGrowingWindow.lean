module

public import NHBandPoisson.IntegratedCompensatedBridgeEnergyDistances

/-! Cutting an L¹ limit to growing threshold intervals preserves the
limiting integrated norm. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem tendsto_integral_indicator_compl_nat_Ico {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun N : ℕ ↦ ∫ x, (Ico (-(N:ℝ)) (N:ℝ))ᶜ.indicator (fun y ↦ |f y|) x)
      atTop (𝓝 0) := by
  let A (N : ℕ) := Ico (-(N:ℝ)) (N:ℝ)
  let F (N : ℕ) := (A N)ᶜ.indicator (fun y ↦ |f y|)
  have hF (N : ℕ) : Integrable (F N) := hf.abs.indicator measurableSet_Ico.compl
  have hBound (N : ℕ) : ∀ᵐ x ∂volume, ‖F N x‖ ≤ |f x| := ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ A N
    · simp only [F,indicator_of_notMem (show x ∉ (A N)ᶜ from fun h ↦ h hx),abs_zero,abs_nonneg]
    · simp only [F,indicator_of_mem (show x ∈ (A N)ᶜ from hx),abs_abs,le_refl]
  have hPoint : ∀ᵐ x ∂volume, Tendsto (fun N : ℕ ↦ F N x) atTop (𝓝 0) := ae_of_all _ fun x ↦ by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|)] with N hN
    have hA : x ∈ A N := ⟨by linarith [neg_abs_le x],(le_abs_self x).trans_lt hN⟩
    exact (indicator_of_notMem (show x ∉ (A N)ᶜ from fun h ↦ h hA) _).symm
  simpa only [F,A,integral_zero] using
    tendsto_integral_of_dominated_convergence (fun y ↦ |f y|)
      (fun N ↦ (hF N).aestronglyMeasurable) hf.abs hBound hPoint

theorem tendsto_scaled_setIntegral_abs_of_integrated_profile
    (p : ℕ) {F : ℕ → ℝ → ℝ} {P : ℝ → ℝ} {K : ℝ}
    (hF : ∀ᶠ N in atTop, Integrable (F N)) (hP : Integrable P)
    (h : Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^p*F N x-P x|) atTop (𝓝 0))
    (hK : Tendsto (fun N : ℕ ↦ (N:ℝ)^p*(∫ x, |F N x|)) atTop (𝓝 K)) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^p*(∫ x in Ico (-(N:ℝ)) (N:ℝ), |F N x|)) atTop (𝓝 K) := by
  let A (N : ℕ) := Ico (-(N:ℝ)) (N:ℝ)
  let U (N : ℕ) (x : ℝ) := (N:ℝ)^p*F N x
  let V (N : ℕ) := (A N).indicator (U N)
  let T (N : ℕ) := ∫ x, |U N x-P x|
  let S (N : ℕ) := ∫ x, (A N)ᶜ.indicator (fun y ↦ |P y|) x
  have hV : ∀ᶠ N in atTop, Integrable (V N) := hF.mono fun N hN ↦
    (hN.const_mul _).indicator measurableSet_Ico
  have hClipped : Tendsto (fun N : ℕ ↦ ∫ x, |V N x-P x|) atTop (𝓝 0) := by
    have hDom : Tendsto (fun N : ℕ ↦ T N+S N) atTop (𝓝 0) := by
      simpa only [add_zero] using h.add (tendsto_integral_indicator_compl_nat_Ico hP)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDom
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hF,hV] with N hN hVN
    have hT := ((hN.const_mul ((N:ℝ)^p)).sub hP).abs
    have hS := hP.abs.indicator (s:=(A N)ᶜ) measurableSet_Ico.compl
    calc
      _ ≤ ∫ x, |U N x-P x|+(A N)ᶜ.indicator (fun y ↦ |P y|) x :=
        integral_mono (hVN.sub hP).abs (hT.add hS) fun x ↦ by
          change |V N x-P x| ≤ |U N x-P x|+(A N)ᶜ.indicator (fun y ↦ |P y|) x
          by_cases hx : x ∈ A N
          · simp only [V,indicator_of_mem hx,indicator_of_notMem
              (show x ∉ (A N)ᶜ from fun ha ↦ ha hx),add_zero,le_refl]
          · simp only [V,indicator_of_notMem hx,zero_sub,abs_neg,indicator_of_mem
              (show x ∈ (A N)ᶜ from hx),le_add_iff_nonneg_left,abs_nonneg]
      _ = _ := integral_add hT hS
  have hUnclipped := tendsto_integral_abs_of_tendsto_integral_abs_sub (F:=U)
    (hF.mono fun N hN ↦ hN.const_mul _) hP h
  have hU (N : ℕ) : (∫ x, |U N x|) = (N:ℝ)^p*(∫ x, |F N x|) := by
    simp_rw [U,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^p),integral_const_mul]
  simp_rw [hU] at hUnclipped
  have hEqK := tendsto_nhds_unique hUnclipped hK
  rw [← hEqK]
  refine (tendsto_integral_abs_of_tendsto_integral_abs_sub hV hP hClipped).congr (fun N ↦ ?_)
  have he (x : ℝ) : |V N x| = (A N).indicator (fun y ↦ |U N y|) x := by
    by_cases hx : x ∈ A N <;> simp [V,hx]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ico]
  simp_rw [U,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^p),integral_const_mul]

end NHBandPoisson
