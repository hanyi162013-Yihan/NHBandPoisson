module

public import NHBandPoisson.CrossoverArcGaugedMomentAssembly

/-! The finite spatial pin and occupied-site weight are kept inside the
physical Gaussian expectation and disappear into the explicit short-arc
second moment after the signed winding sum. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology NNReal

namespace NHBandPoisson

local notation "Ω[" l "]" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)

theorem exists_tendsto_crossoverArcIntervalGaussianMoment_shortArc_allMarks_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧
      ∀ (w : ℂ) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ)
        {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
        ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
          Tendsto (fun n ↦ crossoverArcIntervalGaussianMoment ρ (k n) w d (a n)) atTop
            (𝓝 ((c:ℂ)*(crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ))) := by
  intro S
  obtain ⟨c,hc,hMass,H⟩ := exists_tendsto_crossoverArcPhysicalCompanionWindingMoment_shortArc_allMarks_withIntensity hτ l k hl hk hLen hRatio
  refine ⟨c,hc,hMass,?_⟩
  intro w d a B hB ha
  obtain ⟨r₀,hr₀,HC⟩ := H w d.property.1 d.property.2 a hB ha
  obtain ⟨r₁,hr₁,HZ⟩ := exists_crossoverArcGaussianSpatialError_bounds l k hl hk hLen hRatio w d a ha
  obtain ⟨r₂,K,hr₂,_,HU⟩ := exists_eventually_integral_sq_crossoverArcPhysicalCompanionProduct_winding_le
    l k hLen hk hτ hRatio w d a hB ha
  let r := min (min r₀ r₁) (min r₂ Real.pi)
  refine ⟨r,lt_min (lt_min hr₀ hr₁) (lt_min hr₂ Real.pi_pos),?_⟩
  intro ρ hρ
  have h₀ := HC ρ ⟨hρ.1,(hρ.2.trans (min_le_left _ _)).trans (min_le_left _ _)⟩
  obtain ⟨hBound,hGood⟩ := HZ ρ ⟨hρ.1,(hρ.2.trans (min_le_left _ _)).trans (min_le_right _ _)⟩
  have hSq := HU ρ ⟨hρ.1,(hρ.2.trans (min_le_right _ _)).trans (min_le_left _ _)⟩
  let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
  let U n (m : ℤ) (x : Ω[l n]) := crossoverArcCutPhysicalBackground ρ (k n) m x*crossoverArcCutGaussianCompanion ρ (k n) m w d (a n) x
  let Z n m := crossoverArcGaussianSpatialError ρ (k n) m d w (a n)
  let W (n : ℕ) := ((k n+1:ℕ):ℝ)
  let T n := 3*((l n+1:ℝ)/W n)/2
  let v n m := crossoverRankOneReferenceWindingWeight 0 (W n) (l n+1) m
  let v₀ m := crossoverGaussianWindingWeight (3*τ/2) m
  let g m := crossoverGaussianWindingWeight (3*(τ+1)) m
  have hW n : 0<W n := by unfold W; positivity
  have hT : Tendsto T atTop (𝓝 (3*τ/2)) := by simpa only [T,W,Nat.cast_add_one] using (hRatio.const_mul 3).div_const 2
  have heq n m : v n m=crossoverGaussianWindingWeight (T n) m := by
    simpa only [v,T,Nat.cast_add_one,sub_zero,mul_one] using
      crossoverRankOneReferenceWindingWeight_eq 0 (W n) (l n+1) m (by norm_num) (hW n) (Nat.zero_lt_succ _)
  have hv m : Tendsto (fun n ↦ v n m) atTop (𝓝 (v₀ m)) := by
    simp_rw [heq]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x:=2*Real.pi^2)).div hT (by positivity)).neg.mul_const ((m:ℝ)^2))
  have hU n m : Measurable (U n m) := by
    refine (measurable_crossoverArcCutPhysicalBackground (hLen n) _ _ _).mul ?_
    have hf := (measurable_crossoverArcCenterCompanionReferenceValue (hLen n)  (k n) (k n+1:ℝ) w d m (a n)).comp
      (continuous_crossoverArcGaussianCompanionCoordinates (k n+1:ℝ)).measurable
    exact hf.indicator (measurableSet_crossoverRankOneRegularChartReference _ _ _ _)
  have herr := tendsto_tsum_crossoverArc_small_weight_mul_of_weightedSq ν U Z v v₀ g
    (summable_crossoverGaussianWindingWeight (by positivity : 0<3*(τ+1))) (fun _ ↦ Real.exp_pos _) hv hU
    (fun n m ↦ measurable_crossoverArcGaussianSpatialError (hLen n) ρ (k n) m d w (a n)) hBound hGood (K:=K) (by
      filter_upwards [hSq,hRatio.eventually_le_const (lt_add_one τ)] with n hn hAsp m
      refine ⟨Real.exp_nonneg _,?_,hn m⟩
      rw [heq]
      apply crossoverGaussianWindingWeight_mono_time
      · unfold T; positivity [hW n]
      · unfold T W; rw [Nat.cast_add_one]; linarith only [hAsp,hτ])
  change Tendsto (fun n ↦ crossoverArcIntervalWindingError ρ (k n) w d (a n)) atTop (𝓝 0) at herr
  have h := h₀.add herr
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hSq,hBound] with n hn hb
  symm
  apply crossoverArcIntervalGaussianMoment_eq_occupation_add_error (hLen n)
    ((hρ.2.trans (min_le_right _ _)).trans (min_le_right _ _)) _ _ _ _ _ hb
  intro m
  exact ((memLp_two_iff_integrable_sq_norm (hU n m).aestronglyMeasurable).mpr (hn m).1).integrable (by norm_num)

theorem exists_tendsto_crossoverArcIntervalGaussianMoment_shortArc_allMarks
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      ∀ {w : ℂ} (_hw : w≠0) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ)
        {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
        ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
          Tendsto (fun n ↦ crossoverArcIntervalGaussianMoment ρ (k n) w d (a n)) atTop
            (𝓝 ((c:ℂ)*(crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ))) := by
  obtain ⟨c,hc,_,H⟩ := exists_tendsto_crossoverArcIntervalGaussianMoment_shortArc_allMarks_withIntensity hτ l k hl hk hLen hRatio
  exact ⟨c,hc,fun {w} _ ↦ H w⟩

theorem exists_tendsto_crossoverArcIntervalGaussianMoment_shortArc
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c r : ℝ, 0<c ∧ 0<r ∧ ∀ ρ∈Ioc 0 r,
      Tendsto (fun n ↦ crossoverArcIntervalGaussianMoment ρ (k n) w d (a n)) atTop
        (𝓝 ((c:ℂ)*(crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ))) := by
  obtain ⟨c,hc,H⟩ := exists_tendsto_crossoverArcIntervalGaussianMoment_shortArc_allMarks hτ l k hl hk hLen hRatio
  obtain ⟨r,hr,HR⟩ := H hw d a hB ha
  exact ⟨c,r,hc,hr,HR⟩

end NHBandPoisson
