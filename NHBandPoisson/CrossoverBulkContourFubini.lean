module

public import NHBandPoisson.CrossoverBulkJointDefectSum
public import Mathlib.MeasureTheory.Integral.Prod

/-! Finite sums of sector masses can be taken after the signed radial
integration and before the three remaining integrals. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

theorem mul_lintegral_le_sum_sector_masses
    {α β γ I J K : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Fintype I] [Fintype J] [Fintype K] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ]
    (U : I→Set α) (V : J→Set γ) (hU : ∀ i,MeasurableSet (U i)) (hV : ∀ j,MeasurableSet (V j))
    (B : I→J→K→Prop) [∀ i j k,Decidable (B i j k)]
    (g : I→J→K→α×(β×γ)→ℝ≥0∞) (hg : ∀ i j k,Measurable (g i j k))
    (f : α×(β×γ)→ℝ≥0∞)
    (hPoint : ∀ x, f x ≤ ∑ i,∑ j,∑ k,
      if B i j k then (U i ×ˢ (univ ×ˢ V j)).indicator (g i j k) x else 0)
    (c : ℝ≥0∞) (m : I→J→K→ℝ≥0∞)
    (hInt : ∀ i j k,B i j k → c*(∫⁻ y in U i, ∫⁻ t, ∫⁻ Y in V j,
      g i j k (y,(t,Y)) ∂ρ ∂ν ∂μ)≤m i j k) :
    c*(∫⁻ x,f x ∂μ.prod (ν.prod ρ))≤∑ i,∑ j,∑ k,if B i j k then m i j k else 0 := by
  classical
  let Ω := μ.prod (ν.prod ρ)
  let S (i : I) (j : J) : Set (α×(β×γ)) := U i ×ˢ ((univ : Set β) ×ˢ V j)
  let v (i : I) (j : J) (k : K) (x : α×(β×γ)) := if B i j k then (S i j).indicator (g i j k) x else 0
  have hv (i : I) (j : J) (k : K) : Measurable (v i j k) := by
    by_cases hb : B i j k
    · simpa only [v,if_pos hb] using (hg i j k).indicator ((hU i).prod (MeasurableSet.univ.prod (hV j)))
    · simp only [v,if_neg hb,measurable_const]
  have hsum : (∫⁻ x,∑ i,∑ j,∑ k,v i j k x ∂Ω) =
      ∑ i,∑ j,∑ k,∫⁻ x,v i j k x ∂Ω := by
    rw [lintegral_finsetSum' _ (fun i _ ↦ (Finset.measurable_fun_sum _ fun j _ ↦
      Finset.measurable_fun_sum _ fun k _ ↦ hv i j k).aemeasurable)]
    apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_finsetSum' _ (fun j _ ↦ (Finset.measurable_fun_sum _ fun k _ ↦ (hv i j k)).aemeasurable)]
    apply Finset.sum_congr rfl
    intro j _
    exact lintegral_finsetSum' _ fun k _ ↦ (hv i j k).aemeasurable
  refine (mul_le_mul' le_rfl (lintegral_mono hPoint)).trans ?_
  change c*(∫⁻ x,∑ i,∑ j,∑ k,v i j k x ∂Ω)≤_
  rw [hsum]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hb : B i j k
  · rw [if_pos hb,show v i j k=(S i j).indicator (g i j k) by simp [v,hb]]
    rw [lintegral_indicator ((hU i).prod (MeasurableSet.univ.prod (hV j)))]
    rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ,
      lintegral_prod _ (hg i j k).aemeasurable]
    have hFib (y : α) : (∫⁻ x : β×γ,g i j k (y,x) ∂ν.prod (ρ.restrict (V j))) =
        ∫⁻ t,∫⁻ Y in V j,g i j k (y,(t,Y)) ∂ρ ∂ν :=
      lintegral_prod (fun x ↦ g i j k (y,x))
        (((hg i j k).comp (measurable_const.prodMk measurable_id)).aemeasurable)
    simp_rw [hFib]
    exact hInt i j k hb
  · simp [v,hb]

theorem tendsto_crossoverBulkContourDefectError
    (W : ℕ→ℝ) (L : ℕ→ℕ) (hW : Tendsto W atTop atTop)
    {H A B : ℝ} (hH : 0≤H) (hB : 0≤B)
    (hLength : ∀ᶠ j in atTop,(L j:ℝ)≤H*W j)
    (p p₁ p₂ p₃ : ℕ) {q₁ q₂ q₃ c₁ c₂ c₃ : ℝ}
    (hq₁ : 0<q₁) (hq₂ : 0<q₂) (hq₃ : 0<q₃)
    (hc₁ : 0<c₁) (hc₂ : 0<c₂) (hc₃ : 0<c₃)
    (f : ℕ→ℂ)
    (hError : ∀ᶠ j in atTop,‖f j‖ ≤ A*(W j)^p*Real.exp (B*Real.sqrt (W j))*
      ((1+q₁*(W j)^p₁*Real.exp (-c₁*W j))^L j*
       (1+q₂*(W j)^p₂*Real.exp (-c₂*W j))^L j*
       (1+q₃*(W j)^p₃*Real.exp (-c₃*W j))^L j-1)) :
    Tendsto f atTop (𝓝 0) := by
  let c := min c₁ (min c₂ c₃)
  let s := p₁+p₂+p₃+1
  let K := max 1 (max q₁ (max q₂ q₃))
  let t (q d : ℝ) (p : ℕ) (j : ℕ) := q*(W j)^p*Real.exp (-d*W j)
  have hc : 0<c := lt_min hc₁ (lt_min hc₂ hc₃)
  have hK : 1≤K := le_max_left _ _
  have hRate (q d : ℝ) (i : ℕ) (hq : 0≤q) (hqK : q≤K) (hc' : c≤d) (hi : i≤s) :
      ∀ᶠ j in atTop,0≤t q d i j ∧ t q d i j≤(K*W j)^s*Real.exp (-c*W j) := by
    filter_upwards [hW.eventually_ge_atTop 1] with j hj
    have hWj : 0≤W j := zero_le_one.trans hj
    refine ⟨by unfold t; positivity,?_⟩
    have hq' : q≤K^s := hqK.trans (le_self_pow₀ hK (by unfold s; omega))
    have hExp : Real.exp (-d*W j)≤Real.exp (-c*W j) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc') hWj)
    unfold t
    rw [mul_pow]
    exact mul_le_mul (mul_le_mul hq' (pow_le_pow_right₀ hj hi) (by positivity) (by positivity))
      hExp (Real.exp_nonneg _) (by positivity)
  have h₁ := hRate q₁ c₁ p₁ hq₁.le ((le_max_left _ _).trans (le_max_right _ _))
    (min_le_left _ _) (by unfold s; omega)
  have h₂ := hRate q₂ c₂ p₂ hq₂.le (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _)) (by unfold s; omega)
  have h₃ := hRate q₃ c₃ p₃ hq₃.le (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (by unfold s; omega)
  have hL : ∀ᶠ j in atTop,((L j+L j+L j:ℕ):ℝ)≤(3*H)*W j := by
    filter_upwards [hLength] with j hj
    push_cast
    linarith only [hj]
  have h := tendsto_crossoverJointDefectSum_weighted W L L L hW (show 0≤3*H by positivity)
    hB (zero_le_one.trans hK) hc hL p s (t q₁ c₁ p₁) (t q₂ c₂ p₂) (t q₃ c₃ p₃) (by
      filter_upwards [h₁,h₂,h₃] with j h₁ h₂ h₃
      exact ⟨h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2⟩)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using h.const_mul A)
    (.of_forall fun _ ↦ norm_nonneg _)
  exact hError.mono fun j hj ↦ hj.trans_eq (by unfold t; ring)

end NHBandPoisson
