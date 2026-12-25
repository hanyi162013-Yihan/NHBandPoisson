module

public import NHBandPoisson.CrossoverWindowThinningCauchy
public import NHBandPoisson.PlanarLocalVariationLimit

/-! The factorial expansion for the expectation of a bounded test
passes to the window limit, with exponentially small truncation error. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def windowFactorialCoefficient (σ : Measure ℂ) (r : (j : ℕ)→(Fin j→ℂ)→ℝ)
    (f : PlanarVagueMeasure→ℝ) (j : ℕ) : ℝ :=
  if j=0 then f (listConfiguration []) else
    (∫ x,configurationDifference (f ∘ listConfiguration) (List.ofFn x) [] * r j x ∂windowTupleMeasure σ j) /
      j.factorial

theorem tendsto_integral_weighted_of_L1 {X : Type*} [MeasurableSpace X] (ψ : Measure X)
    (r : ℕ→X→ℝ) (s : X→ℝ) {a : X→ℝ} (ha : Measurable a) {M : ℝ} (hAB : ∀ x,|a x|≤M)
    (hR : ∀ᶠ n in atTop,Integrable (r n) ψ) (hS : Integrable s ψ)
    (hL1 : Tendsto (fun n ↦ ∫ x,|r n x-s x| ∂ψ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,a x*r n x ∂ψ) atTop (𝓝 (∫ x,a x*s x ∂ψ)) := by
  have hInt (v : X→ℝ) (hv : Integrable v ψ) : Integrable (fun x ↦ a x*v x) ψ :=
    hv.bdd_mul ha.aestronglyMeasurable (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hAB x)
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) _
    (by simpa only [mul_zero] using hL1.const_mul M)
  filter_upwards [hR] with n hn
  have hD : Integrable (fun x ↦ r n x-s x) ψ := hn.sub hS
  rw [Real.dist_eq,← integral_sub (hInt _ hn) (hInt _ hS)]
  simp_rw [← mul_sub]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  exact integral_mono (hInt _ hD).abs (hD.abs.const_mul _) fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hAB x) (abs_nonneg _)

private theorem tendsto_windowFactorialCoefficient_of_L1
    (σ : Measure ℂ) (r : ℕ→(j : ℕ)→(Fin j→ℂ)→ℝ) (s : (j : ℕ)→(Fin j→ℂ)→ℝ)
    {f : PlanarVagueMeasure→ℝ} (hf : Measurable f) (hf₀ : ∀ p,0≤f p ∧ f p≤1)
    (j : ℕ) (hR : 0<j → ∀ᶠ n in atTop,Integrable (r n j) (windowTupleMeasure σ j))
    (hS : 0<j → Integrable (s j) (windowTupleMeasure σ j))
    (hL1 : 0<j → Tendsto (fun n ↦ ∫ x,|r n j x-s j x| ∂windowTupleMeasure σ j) atTop (𝓝 0)) :
    Tendsto (fun n ↦ windowFactorialCoefficient σ (r n) f j) atTop (𝓝 (windowFactorialCoefficient σ s f j)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa only [windowFactorialCoefficient,ite_true] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ f (listConfiguration [])) atTop (𝓝 (f (listConfiguration []))))
  let ψ := windowTupleMeasure σ j
  let a (x : Fin j→ℂ) := configurationDifference (f ∘ listConfiguration) (List.ofFn x) []
  let M : ℝ := 2^(j-1)
  have ha : Measurable a := measurable_configurationDifference_ofFn hf
  have hAB (x : Fin j→ℂ) : |a x|≤M := by
    have hNot : List.ofFn x≠[] := fun he ↦ hj.ne' (by simpa using congrArg List.length he)
    have h := abs_configurationDifference_le_of_unitInterval
      (fun l ↦ hf₀ (listConfiguration l)) (List.ofFn x) [] hNot
    rw [List.length_ofFn] at h
    exact h
  have h := tendsto_integral_weighted_of_L1 ψ (fun n ↦ r n j) (s j) ha hAB (hR hj) (hS hj) (hL1 hj)
  simpa only [windowFactorialCoefficient,ite_eq_right hj.ne'] using h.div_const (j.factorial:ℝ)

theorem tendsto_windowFactorialExpansion
    (σ : Measure ℂ) (μ : ℕ→Measure WindowConfigurationState) [∀ n,IsProbabilityMeasure (μ n)]
    (r : ℕ→(j : ℕ)→(Fin j→ℂ)→ℝ) (s : (j : ℕ)→(Fin j→ℂ)→ℝ)
    (hR : ∀ j>0,∀ᶠ n in atTop,HasWindowFactorialDensityAt (μ n) σ j (r n j))
    (hS : ∀ j>0,Integrable (s j) (windowTupleMeasure σ j))
    (hL1 : ∀ j>0,Tendsto (fun n ↦ ∫ x,|r n j x-s j x| ∂windowTupleMeasure σ j) atTop (𝓝 0))
    (hCount : ∀ n,Integrable (fun p : WindowConfigurationState ↦ (5:ℝ)^p.1) (μ n))
    {C : ℝ} (hCountBound : ∀ n,(∫ p : WindowConfigurationState,(5:ℝ)^p.1 ∂μ n)≤C)
    {f : PlanarVagueMeasure→ℝ} (hf : Measurable f) (hf₀ : ∀ p,0≤f p ∧ f p≤1)
    {a : ℝ} (hObs : Tendsto (fun n ↦ ∫ p,f (FinitePlanarPoisson.configuration p) ∂μ n) atTop (𝓝 a)) :
    Tendsto (fun m : ℕ ↦ ∑ j∈Finset.range m,windowFactorialCoefficient σ s f j) atTop (𝓝 a) := by
  let A n := ∫ p,f (FinitePlanarPoisson.configuration p) ∂μ n
  let F n m := ∑ j∈Finset.range m,windowFactorialCoefficient σ (r n) f j
  let G m := ∑ j∈Finset.range m,windowFactorialCoefficient σ s f j
  have hLim (m : ℕ) : Tendsto (fun n ↦ F n m) atTop (𝓝 (G m)) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_windowFactorialCoefficient_of_L1 σ r s hf hf₀ j
      (fun hj ↦ (hR j hj).mono fun _ hn ↦ hn.integrable_density) (hS j) (hL1 j)
  have hError (m : ℕ) (hm : 0<m) : |a-G m|≤(2:ℝ)⁻¹^m*C := by
    apply le_of_tendsto (hObs.sub (hLim m)).abs
    have hAll : ∀ᶠ n in atTop,∀ j ∈ Finset.range (m+1),0<j→
        HasWindowFactorialDensityAt (μ n) σ j (r n j) := by
      apply (Finset.range (m+1)).eventually_all.2
      intro j _
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact .of_forall fun _ h ↦ (Nat.lt_irrefl 0 h).elim
      · exact (hR j hj).mono fun _ h _ ↦ h
    filter_upwards [hAll] with n hn
    have hd (j : ℕ) (hj : 0<j) (hjm : j≤m) : HasWindowFactorialDensityAt (μ n) σ j (r n j) :=
      hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)) hj
    have hF : (∑ j∈Finset.range m,∫ p,thinningCoefficient (f ∘ listConfiguration) j (windowStatePoints p) ∂μ n)=F n m := by
      apply Finset.sum_congr rfl
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hJ
      · simp [windowFactorialCoefficient]
      · rw [windowFactorialCoefficient,ite_eq_right hJ.ne']
        exact ((hd j hJ (Finset.mem_range.mp hj).le).integral_thinningCoefficient hJ hf hf₀).2
    have h := abs_integral_configuration_sub_truncation_le hd hm hf hf₀
    rw [hF] at h
    have hNonneg : 0≤∫ x,r n m x ∂windowTupleMeasure σ m := by
      have ht := (hd m hm le_rfl).integral_choose.2
      have hCh : 0≤∫ p : WindowConfigurationState,(p.1.choose m:ℝ) ∂μ n :=
        integral_nonneg fun _ ↦ Nat.cast_nonneg _
      rw [ht] at hCh
      simpa only [zero_mul] using (le_div_iff₀ (show 0<(m.factorial:ℝ) by positivity)).mp hCh
    have hW := factorialThinningTail_le_of_powCount (hd m hm le_rfl) (hCount n)
    refine h.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNonneg) (by positivity)).trans
      (hW.trans (mul_le_mul_of_nonneg_left (hCountBound n) (by positivity))))
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le _ _)
  have hDecay : Tendsto (fun m : ℕ ↦ (2:ℝ)⁻¹^m*C) atTop (𝓝 0) := by
    have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(2:ℝ)⁻¹ by norm_num)
      (show (2:ℝ)⁻¹<1 by norm_num)
    simpa only [zero_mul] using hPow.mul_const C
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) _ hDecay
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [Real.dist_eq,abs_sub_comm]
  exact hError m hm

end NHBandPoisson
