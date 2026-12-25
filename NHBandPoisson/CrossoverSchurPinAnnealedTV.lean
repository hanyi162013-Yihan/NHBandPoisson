module

public import NHBandPoisson.CrossoverSchurPinConditionalLaw

/-! Averaging the conditional pin total variation distance against
the true nonlinear positive frame law gives an error tending to zero.
The finite and continuum pin laws use the same frame readout. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology NNReal ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X" => C(unitInterval, Fin 2 → ℝ) × C(unitInterval, Fin 2 → Fin 2 → ℂ)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem tendsto_trueFrame_crossoverRankTwoConditionalPinTV_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (s : ℕ → ℂ) (hs : ∀ᶠ n in atTop, ‖s n‖ ≤ 1) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)
      {v | ε < crossoverRankTwoConditionalPinTV (W n) (s n) z v}) atTop (𝓝 0) := by
  have hw n : 0 < (W n:ℝ) := by exact_mod_cast hW n
  let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (hq n) (hBulk n) (hw n)
  apply tendsto_ginibreFrameNormalizedTrueTangentMeasure_of_quadratic_null 1 q hq₀ hδ hδ'
    hq hBulk hQL l W hL hW hWide hτ hRatio hFin
  let A n := (crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin n)).normalize
  let μ n := (A n : Measure U[l n])
  let Y n := crossoverClosedTangentStatePath 2 (l n)
  let ν n := (A n).map (Y n)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (A n : Measure U[l n]))
  have hq₀' : q₀ ≤ 1-δ := le_of_tendsto hQL (.of_forall hBulk)
  obtain ⟨_,_,_,Q,hQ,_⟩ := exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference
    1 q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL (fun n ↦ (W n:ℝ)) hw hWide hτ hRatio hFin
  have ht := isTightMeasureSet_of_isCompact_closure (hQ.isCompact_insert_range).closure
  apply tendsto_order.2
  refine ⟨fun _ hp ↦ .of_forall fun _ ↦ hp.trans_le measureReal_nonneg,?_⟩
  intro p hp
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (p/3)) (ENNReal.ofReal_pos.mpr (by positivity))
  have hY (n : ℕ) : (μ n).real {v | Y n v ∉ K} ≤ p/3 := by
    change ((μ n) (Y n ⁻¹' Kᶜ)).toReal ≤ _
    rw [← Measure.map_apply (measurable_crossoverClosedTangentStatePath 2 (l n)) hK.isClosed.measurableSet.compl]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hTail (ν n : Measure X) ⟨ν n,mem_insert_of_mem _ (mem_range_self n),rfl⟩)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨m,hm,hLower⟩ : ∃ m > 0, ∀ x ∈ K, m ≤ crossoverSchurPinPathMass z (-z) x := by
    by_cases hn : K.Nonempty
    · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn (continuous_crossoverSchurPinPathMass z (-z)).continuousOn
      exact ⟨_,crossoverSchurPinPathMass_pos z (-z) x,fun _ hy ↦ hmin hy⟩
    · exact ⟨1,zero_lt_one,fun x hx ↦ (hn ⟨x,hx⟩).elim⟩
  have hErr := tendsto_quadraticFrame_crossoverRankTwoBulkPinError_gt q hq₀ hδ hδ' hq hBulk hQL
    l hL (fun n ↦ (W n:ℝ)) hw hWide hτ hRatio hFin s hs z 0
    (show 0 < ε*m/2 by positivity)
  filter_upwards [hErr.eventually_le_const (show 0 < p/3 by positivity)] with n hn
  have hSub : {v | ε < crossoverRankTwoConditionalPinTV (W n) (s n) z v} ⊆
      {v | Y n v ∉ K} ∪ {v | ε*m/2 < crossoverRankTwoBulkPinError (W n) 0 (s n) z v} := by
    intro v hv
    by_contra h
    have hx : Y n v ∈ K := by by_contra h'; exact h (Or.inl h')
    have hd : crossoverRankTwoBulkPinError (W n) 0 (s n) z v ≤ ε*m/2 :=
      le_of_not_gt fun h' ↦ h (Or.inr h')
    have hUp := (crossoverRankTwoConditionalPinTV_bounds (hw n) (s n) z v).2.2
    apply (not_lt_of_ge (hUp.trans ?_)) hv
    apply (div_le_iff₀ (crossoverSchurPinPathMass_pos z (-z) _)).2
    linarith only [hd,mul_le_mul_of_nonneg_left (hLower _ hx) hε.le]
  exact ((measureReal_mono (μ := μ n) hSub).trans ((measureReal_union_le _ _).trans
    (add_le_add (hY n) hn))).trans_lt (by linarith)

theorem tendsto_lintegral_ofReal_of_bounded_two_of_null_events {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (hm : ∀ n, μ n univ ≤ 1) (f : ∀ n, Ω n → ℝ)
    (hB : ∀ n x, f n x ≤ 2)
    (hP : ∀ r > 0, Tendsto (fun n ↦ μ n {x | r < f n x}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂μ n) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases htop : ε = ⊤
  · simp [htop]
  let r := ε.toReal/2
  have hr : 0 < r := half_pos (ENNReal.toReal_pos hε.ne' htop)
  have hsum : ENNReal.ofReal r + ENNReal.ofReal r = ε := by
    rw [← ENNReal.ofReal_add hr.le hr.le,show r+r = ε.toReal by dsimp [r]; ring,ENNReal.ofReal_toReal htop]
  have h2 := (ENNReal.continuous_const_mul (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).continuousAt.tendsto.comp (hP r hr)
  have hEv : ∀ᶠ n in atTop, (2:ℝ≥0∞)*μ n {x | r < f n x} ≤ ENNReal.ofReal r := by
    apply ENNReal.tendsto_nhds_zero.1 _ _ (ENNReal.ofReal_pos.mpr hr)
    simpa only [Function.comp_def,mul_zero] using h2
  filter_upwards [hEv] with n hn
  let D := toMeasurable (μ n) {x | r < f n x}
  have hD : MeasurableSet D := measurableSet_toMeasurable ..
  let F (x : Ω n) := ENNReal.ofReal (f n x)
  rw [← lintegral_add_compl F hD]
  have h₁ : ∫⁻ x in D, F x ∂μ n ≤ ENNReal.ofReal r := by
    have hh : ∫⁻ x in D, F x ∂μ n ≤ ∫⁻ _ in D, (2:ℝ≥0∞) ∂μ n :=
      lintegral_mono (fun x ↦ (ENNReal.ofReal_le_ofReal (hB n x)).trans_eq (by norm_num))
    rw [lintegral_const,Measure.restrict_apply_univ,show μ n D = _ from measure_toMeasurable _] at hh
    exact hh.trans hn
  have h₂ : ∫⁻ x in Dᶜ, F x ∂μ n ≤ ENNReal.ofReal r := by
    have hh : ∫⁻ x in Dᶜ, F x ∂μ n ≤ ∫⁻ _ in Dᶜ, ENNReal.ofReal r ∂μ n := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hD.compl] with x hx
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun h ↦ hx (subset_toMeasurable _ _ h))
    rw [lintegral_const,Measure.restrict_apply_univ] at hh
    exact hh.trans ((mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans (hm n))).trans_eq (mul_one _))
  exact (add_le_add h₁ h₂).trans_eq hsum

/-- Annealed total variation error between the normalized conditional
Gaussian laws of the two physical pin coordinates viewed as a complex
variable. The expectation uses the true finite positive-frame law. -/
theorem tendsto_lintegral_trueFrame_crossoverRankTwoConditionalPinTV
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (s : ℕ → ℂ) (hs : ∀ᶠ n in atTop, ‖s n‖ ≤ 1) (z : ℂ) :
    Tendsto (fun n ↦ ∫⁻ v, ENNReal.ofReal (crossoverRankTwoConditionalPinTV (W n) (s n) z v)
      ∂ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)) atTop (𝓝 0) := by
  apply tendsto_lintegral_ofReal_of_bounded_two_of_null_events
  · intro n
    let ν := ginibreFrameTrueTangentMeasure 1 (l n) (W n) (q n)
    change (ν univ)⁻¹ * ν univ ≤ 1
    by_cases h₀ : ν univ = 0
    · simp [h₀]
    by_cases h₁ : ν univ = ⊤
    · simp [h₁]
    rw [ENNReal.inv_mul_cancel h₀ h₁]
  · intro n v
    exact (crossoverRankTwoConditionalPinTV_bounds (by exact_mod_cast hW n) (s n) z v).2.1
  · exact fun r hr ↦ tendsto_trueFrame_crossoverRankTwoConditionalPinTV_gt q hq₀ hδ hδ' hq hBulk hQL
      l W hL hW hWide hτ hRatio s hs z hr

end NHBandPoisson
