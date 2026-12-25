module

public import ReferenceRingRadialTail
public import NHBandPoisson.CrossoverArcNormalizedShortArcDensity

/-! The circular-law intensity at the origin fixes the absolute scale of
the rank-one interval-marked Schur density for every positive aspect ratio. -/

@[expose] public noncomputable section

open Filter
open scoped Topology NNReal ENNReal

namespace NHBandPoisson

theorem tendsto_crossoverArcIntervalCenterDensity_shortArc
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) (a : ∀ n, Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    Tendsto (fun n ↦ (crossoverArcIntervalCenterDensity (k n) w d (a n)).toReal) atTop
      (𝓝 (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2) / Real.pi)) := by
  apply tendsto_crossoverArcIntervalCenterDensity_shortArc_of_centerIntensity hτ l k hl hk hLen hRatio
    _ w d a hB ha
  exact tendsto_crossoverRankOneSpectralDensity hτ l k hl hk hLen (by simpa using hRatio)
    (fun _ ↦ 0) 0 (by simp) tendsto_const_nhds

theorem tendsto_crossoverArcIntervalCenterDensity_shortArc_ennreal
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) (a : ∀ n, Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    Tendsto (fun n ↦ crossoverArcIntervalCenterDensity (k n) w d (a n)) atTop
      (𝓝 (ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2) / Real.pi))) := by
  intro S
  have h := tendsto_crossoverArcIntervalCenterDensity_shortArc hτ l k hl hk hLen hRatio w d a hB ha
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).congr'
  filter_upwards [eventually_pi_mul_crossoverArcIntervalCenterDensity_eq_signed hτ l k hk hLen hRatio w d a hB ha] with n hn
  exact ENNReal.ofReal_toReal hn.1

/-- At zero microscopic mark the mass of an interval of length d is d/π. -/
theorem tendsto_crossoverArcIntervalCenterDensity_zeroMark
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (a : ∀ n, Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    Tendsto (fun n ↦ (crossoverArcIntervalCenterDensity (k n) 0 d (a n)).toReal) atTop
      (𝓝 ((d:ℝ) / Real.pi)) := by
  have h := tendsto_crossoverArcIntervalCenterDensity_shortArc hτ l k hl hk hLen hRatio 0 d a hB ha
  have hM (K : ℝ→ℝ) (T : ℝ) : crossoverArcShortArcSecondMoment K T d 0=(d:ℝ) := by
    unfold crossoverArcShortArcSecondMoment
    simp only [mul_zero,Real.exp_zero,one_mul]
    rw [tsum_eq_single 0]
    · simp [crossoverArcShortArcCoefficient]
    · intro m hm
      simp [zero_pow hm]
  simpa only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),hM] using h

/-- For fixed mark and arc, the same width threshold controls every spatial
profile with the prescribed supremum bound. -/
theorem eventually_crossoverArcIntervalCenterDensity_uniform_profiles
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) {B : ℝ} (hB : 0≤B) {ε : ℝ} (hε : 0<ε) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    let M := crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2) / Real.pi
    ∀ᶠ n in atTop, ∀ a : Fin (l n+1)→ℂ, (∀ i,‖a i‖≤B) →
      dist (crossoverArcIntervalCenterDensity (k n) w d a).toReal M < ε := by
  classical
  intro S M
  let bad (n : ℕ) (a : Fin (l n+1)→ℂ) :=
    (∀ i,‖a i‖≤B) ∧ ε ≤ dist (crossoverArcIntervalCenterDensity (k n) w d a).toReal M
  let a (n : ℕ) : Fin (l n+1)→ℂ :=
    if h : ∃ v, bad n v then h.choose else 0
  have ha (n : ℕ) (i : Fin (l n+1)) : ‖a n i‖≤B := by
    unfold a
    split
    next h => exact h.choose_spec.1 i
    next => simpa using hB
  have h := tendsto_crossoverArcIntervalCenterDensity_shortArc hτ l k hl hk hLen hRatio w d a hB ha
  filter_upwards [(Metric.tendsto_nhds.mp h) ε hε] with n hn
  intro v hv
  by_contra! hfail
  have hex : ∃ v, bad n v := ⟨v,hv,hfail⟩
  have haBad : bad n (a n) := by simpa only [a,dite_eq_left hex] using hex.choose_spec
  exact (not_lt_of_ge haBad.2) hn

end NHBandPoisson
