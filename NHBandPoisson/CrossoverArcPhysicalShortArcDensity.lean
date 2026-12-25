module

public import NHBandPoisson.CrossoverArcPrincipalMarginalPositivity
public import NHBandPoisson.CrossoverArcPrincipalMomentRatio
public import NHBandPoisson.CrossoverArcCompanionPhysicalChart

/-! The microscopic rank-one spatial Schur density at the center, for
interval marks. Its limit has one common normalization for all nonzero
sources, all arc lengths, and all uniformly bounded spatial data. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverArcIntervalCenterDensity (k : ℕ) (w : ℂ) (d : unitInterval) (a : J→ℂ) : ℝ≥0∞ :=
  let m := l + (l+1)*k
  let h : (l+1)*(1+k)=m+1 := by dsimp only [m]; ring
  let A := crossoverArcDiscreteInterval l d
  crossoverRingArcSpatialCompanionDensity h (Nat.add_comm 1 m) A a
    (crossoverArcIntervalMicroscopicScale l k : ℂ) 0 w (fun _ ↦ (∑ i∈A, a i)/(l+1:ℂ))

theorem eventually_pi_mul_crossoverArcIntervalCenterDensity_eq_signed {τ : ℝ} (hτ : 0<τ)
    (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop) (hLen : ∀ n, 3≤l n+1)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) (a : ∀ n, Fin (l n+1)→ℂ) {B : ℝ}
    (hB : 0≤B) (ha : ∀ n i, ‖a n i‖≤B) :
    ∀ᶠ n in atTop, crossoverArcIntervalCenterDensity (k n) w d (a n) ≠ ⊤ ∧
      Real.pi * (crossoverArcIntervalCenterDensity (k n) w d (a n)).toReal =
        (crossoverArcPrincipalIntervalMoment (k n) w d (a n)).re := by
  let σ n := crossoverArcIntervalMicroscopicScale (l n) (k n)
  let β n (i : Fin (l n + 1)) := (σ n : ℂ)*a n i
  let g n (i : Fin (l n + 1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let γ n := crossoverArcIntervalGauge d (a n) w
  obtain ⟨δ,hδ,H⟩ := exists_tendsto_crossoverArcCompanionDefectSum
  let ε := min δ (Real.pi / 2)
  have hε : ε ∈ Ioc 0 δ := ⟨lt_min hδ (half_pos Real.pi_pos),min_le_left _ _⟩
  have hπ : 2*ε≤Real.pi := by linarith only [min_le_right δ (Real.pi/2)]
  have hBudget := eventually_crossoverArcPrincipalInterval_source_bounds l k hLen hRatio w d a hB ha
  obtain ⟨hTop,_⟩ := H ε hε l k β g (fun n ↦ (σ n:ℂ)*w) γ (fun n ↦ σ n*B)
    hk (show 0 < τ+1 by positivity) (sq_nonneg (B+‖w‖)) (Real.exp_nonneg (2*(‖w‖*B))) hBudget
  filter_upwards [hTop] with n hn
  let A := crossoverArcDiscreteInterval (l n) d
  have hA : A.Nonempty := ⟨_,Finset.mem_Iic.mpr le_rfl⟩
  have hG (i) : g n i=(if i∈A then (1:ℂ) else 0) := crossoverArcIntervalMark_mesh_eq d i
  have hg : ∃ i,g n i≠0 := by
    obtain ⟨i,hi⟩ := hA
    exact ⟨i,by simp [hG,hi]⟩
  let m := l n+(l n+1)*k n
  have h : (l n+1)*(1+k n)=m+1 := by unfold m; ring
  let b (_ : ℂ) := (∑ i∈A, a n i)/(l n+1:ℂ)
  have hσ : (k n+1:ℝ)*(l n+1:ℝ)*‖(σ n:ℂ)‖^2=1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact crossoverArcIntervalMicroscopicScale_normalization _ _
  have hSite : (fun i ↦ crossoverRingArcSpatialSite (k:=k n) A (a n) (σ n:ℂ) 0 (i,0))=β n := by
    funext i
    simp [crossoverRingArcSpatialSite,β]
  have hGauge : -w*conj (b 0)=γ n := neg_mul _ _
  have hDensity := crossoverRingArcSpatialCompanionDensity_eq_marginalMass (hLen n)
    h (Nat.add_comm 1 m) A hA (a n) (σ n:ℂ) 0 w b hσ (ε:=ε) (ρ:=2*ε) le_rfl hπ
  dsimp only at hDensity
  rw [hSite,← funext hG,hGauge] at hDensity
  have hY := hDensity hn
  change crossoverArcIntervalCenterDensity (k n) w d (a n) = _ at hY
  have hMass := crossoverArcCompanionPrincipalMarginalMass_eq_signed_add_negative
    (hLen n) (k n) (β n) (g n) ((σ n:ℂ)*w) (γ n) (ε:=ε) (ρ:=2*ε) le_rfl hπ hn
  dsimp only at hMass
  rw [crossoverArcCompanionPrincipalMarginalNegativeMass_eq_zero (hLen n) _ _ _ hg,add_zero] at hMass
  have hC := crossoverRankOnePhysicalNormalization_pos (δ:=1) zero_lt_one le_rfl (l n) (k n) 0 (by norm_num)
  have hM : 0≤crossoverArcCompanionMarginalMass (k n) (β n) (g n) ((σ n:ℂ)*w) (γ n)
      crossoverPinnedRankOnePrincipalChart :=
    div_nonneg (integral_nonneg fun _ ↦ le_max_right _ _) hC.le
  rw [hY,ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) hM),
    ← mul_assoc,mul_inv_cancel₀ Real.pi_ne_zero,one_mul]
  exact ⟨ENNReal.ofReal_ne_top,hMass⟩

theorem exists_tendsto_crossoverArcIntervalCenterDensity_shortArc_withIntensity {τ : ℝ} (hτ : 0<τ)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧ ∀ (w : ℂ) (d : unitInterval)
      (a : ∀ n, Fin (l n+1)→ℂ) {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
      Tendsto (fun n ↦ (crossoverArcIntervalCenterDensity (k n) w d (a n)).toReal) atTop
        (𝓝 ((c/Real.pi)*crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2))) := by
  intro S
  obtain ⟨c,hc,hMass,H⟩ := exists_tendsto_crossoverArcPrincipalIntervalMoment_shortArc_allMarks_withIntensity hτ l k hl hk hLen hRatio
  refine ⟨c,hc,hMass,?_⟩
  intro w d a B hB ha
  have h := Complex.continuous_re.continuousAt.tendsto.comp (H w d a hB ha)
  have hEq := eventually_pi_mul_crossoverArcIntervalCenterDensity_eq_signed hτ l k hk hLen hRatio w d a hB ha
  have h' := h.div_const Real.pi
  simp only [Function.comp_apply,Complex.re_ofReal_mul,Complex.ofReal_re] at h'
  rw [div_mul_eq_mul_div]
  apply h'.congr'
  filter_upwards [hEq] with n hn
  rw [← hn.2,mul_div_cancel_left₀ _ Real.pi_ne_zero]

theorem exists_tendsto_crossoverArcIntervalCenterDensity_shortArc {τ : ℝ} (hτ : 0<τ)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧ ∀ {w : ℂ} (_hw : w≠0) (d : unitInterval)
      (a : ∀ n, Fin (l n+1)→ℂ) {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
      Tendsto (fun n ↦ (crossoverArcIntervalCenterDensity (k n) w d (a n)).toReal) atTop
        (𝓝 ((c/Real.pi)*crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2))) := by
  obtain ⟨c,hc,_,H⟩ := exists_tendsto_crossoverArcIntervalCenterDensity_shortArc_withIntensity hτ l k hl hk hLen hRatio
  exact ⟨c,hc,fun {w} _ ↦ H w⟩

theorem tendsto_crossoverArcIntervalCenterDensity_ratio
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w w₀ : ℂ} (hw : w≠0) (hw₀ : w₀≠0) (d d₀ : unitInterval) (hd₀ : 0<(d₀:ℝ))
    (a a₀ : ∀ n,Fin (l n+1)→ℂ) {B B₀ : ℝ} (hB : 0≤B) (hB₀ : 0≤B₀)
    (ha : ∀ n i,‖a n i‖≤B) (ha₀ : ∀ n i,‖a₀ n i‖≤B₀) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    let M (v : ℂ) (s : unitInterval) :=
      crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S s (‖v‖^2)
    (∀ᶠ n in atTop, 0<(crossoverArcIntervalCenterDensity (k n) w₀ d₀ (a₀ n)).toReal) ∧
      Tendsto (fun n ↦ (crossoverArcIntervalCenterDensity (k n) w d (a n)).toReal /
        (crossoverArcIntervalCenterDensity (k n) w₀ d₀ (a₀ n)).toReal) atTop (𝓝 (M w d / M w₀ d₀)) := by
  intro S M
  have hS : 0<S := by change 0<3*τ/2; positivity
  have ht : 0<S⁻¹ := inv_pos.mpr hS
  have hM : 0<M w₀ d₀ := (crossoverArcShortArcSecondMoment_bounds
    (continuous_crossoverArcCircleHeatValue ht) (crossoverArcCircleHeatValue_nonneg _)
    (crossoverArcCircleHeatValue_periodic _) (integral_crossoverArcCircleHeatValue ht)
    hd₀ d₀.property.2 S.coe_nonneg (sq_nonneg ‖w₀‖)).1
  obtain ⟨c,hc,H⟩ := exists_tendsto_crossoverArcIntervalCenterDensity_shortArc hτ l k hl hk hLen hRatio
  have h₀ := H hw₀ d₀ a₀ hB₀ ha₀
  have hp := div_pos hc Real.pi_pos
  have hr : 0<(c/Real.pi)*M w₀ d₀ := mul_pos hp hM
  refine ⟨h₀.eventually_const_lt hr,?_⟩
  have h := (H hw d a hB ha).div h₀ hr.ne'
  change Tendsto _ atTop (𝓝 (((c/Real.pi)*M w d)/((c/Real.pi)*M w₀ d₀))) at h
  rwa [mul_div_mul_left _ _ hp.ne'] at h

end NHBandPoisson
