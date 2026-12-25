module

public import CrossoverArcAbsoluteCalibration

/-! Recenter the interval density at a microscopic pin and make the
calibrated bound uniform over bounded profiles and pin positions. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

variable {l : ℕ}

def crossoverArcIntervalPinProfile (d : unitInterval) (a : Fin (l+1)→ℂ)
    (z : ℂ) (i : Fin (l+1)) : ℂ :=
  a i + if i∈crossoverArcDiscreteInterval l d then z else 0

def crossoverArcIntervalPinGauge (d : unitInterval) (a : Fin (l+1)→ℂ) (z : ℂ) : ℂ :=
  (∑ i∈crossoverArcDiscreteInterval l d,crossoverArcIntervalPinProfile d a z i)/(l+1:ℂ)

def crossoverArcIntervalPinDensity (k : ℕ) (z w : ℂ) (d : unitInterval)
    (a : Fin (l+1)→ℂ) : ℝ≥0∞ :=
  let m := l+(l+1)*k
  let h : (l+1)*(1+k)=m+1 := by dsimp only [m]; ring
  crossoverRingArcSpatialCompanionDensity h (Nat.add_comm 1 m)
    (crossoverArcDiscreteInterval l d) a (crossoverArcIntervalMicroscopicScale l k : ℂ)
    z w (crossoverArcIntervalPinGauge d a)

theorem crossoverArcIntervalPinDensity_eq_centerDensity (k : ℕ) (z w : ℂ)
    (d : unitInterval) (a : Fin (l+1)→ℂ) :
    crossoverArcIntervalPinDensity k z w d a =
      crossoverArcIntervalCenterDensity k w d (crossoverArcIntervalPinProfile d a z) := by
  unfold crossoverArcIntervalPinDensity crossoverArcIntervalCenterDensity
  unfold crossoverRingArcSpatialCompanionDensity
  have h (m : ℕ) (h : (l+1)*(1+k)=m+1) :
      (crossoverRingArcSpatialSite (crossoverArcDiscreteInterval l d) a
        (crossoverArcIntervalMicroscopicScale l k : ℂ) z ∘ schurFlagRingLayout h (Nat.add_comm 1 m)) =
      (crossoverRingArcSpatialSite (crossoverArcDiscreteInterval l d)
        (crossoverArcIntervalPinProfile d a z) (crossoverArcIntervalMicroscopicScale l k : ℂ) 0 ∘
        schurFlagRingLayout h (Nat.add_comm 1 m)) := by
    funext i
    simp [crossoverRingArcSpatialSite,crossoverArcIntervalPinProfile]
  dsimp only
  rw [h]
  rfl

theorem norm_crossoverArcIntervalPinProfile_le (d : unitInterval) (a : Fin (l+1)→ℂ)
    (z : ℂ) (i : Fin (l+1)) : ‖crossoverArcIntervalPinProfile d a z i‖≤‖a i‖+‖z‖ := by
  unfold crossoverArcIntervalPinProfile
  split_ifs
  · exact norm_add_le _ _
  · simpa only [add_zero] using le_add_of_nonneg_right (norm_nonneg z)

/-- The profile-selection argument applies to the extended density so the
uniform finite upper bound also precludes infinite masses. -/
theorem eventually_crossoverArcIntervalCenterDensity_le_uniform_profiles
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) {B : ℝ} (hB : 0≤B) {C : ℝ≥0∞}
    (hC : let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹)
        S d (‖w‖^2)/Real.pi)<C) :
    ∀ᶠ n in atTop,∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
      crossoverArcIntervalCenterDensity (k n) w d a≤C := by
  classical
  let bad (n : ℕ) (a : Fin (l n+1)→ℂ) :=
    (∀ i,‖a i‖≤B) ∧ C<crossoverArcIntervalCenterDensity (k n) w d a
  let a (n : ℕ) : Fin (l n+1)→ℂ := if h : ∃ v, bad n v then h.choose else 0
  have ha (n : ℕ) (i : Fin (l n+1)) : ‖a n i‖≤B := by
    unfold a
    split
    next h => exact h.choose_spec.1 i
    next => simpa using hB
  have h := tendsto_crossoverArcIntervalCenterDensity_shortArc_ennreal hτ l k hl hk hLen hRatio w d a hB ha
  filter_upwards [h.eventually_lt_const hC] with n hn
  intro v hv
  by_contra! hfail
  have hex : ∃ v, bad n v := ⟨v,hv,hfail⟩
  have haBad : bad n (a n) := by simpa only [a,dite_eq_left hex] using hex.choose_spec
  exact (not_lt_of_ge haBad.2.le) hn

theorem eventually_crossoverArcIntervalPinDensity_le_uniform_profiles
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) {B R : ℝ} (hB : 0≤B) (hR : 0≤R) {C : ℝ≥0∞}
    (hC : let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹)
        S d (‖w‖^2)/Real.pi)<C) :
    ∀ᶠ n in atTop,∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) → ∀ z : ℂ,‖z‖≤R →
      crossoverArcIntervalPinDensity (k n) z w d a≤C := by
  filter_upwards [eventually_crossoverArcIntervalCenterDensity_le_uniform_profiles
    hτ l k hl hk hLen hRatio w d (add_nonneg hB hR) hC] with n hn
  intro a ha z hz
  rw [crossoverArcIntervalPinDensity_eq_centerDensity]
  exact hn _ fun i ↦ (norm_crossoverArcIntervalPinProfile_le d a z i).trans (add_le_add (ha i) hz)

theorem eventually_lintegral_crossoverArcIntervalPinDensity_le_uniform_profiles
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) {B R : ℝ} (hB : 0≤B) (hR : 0≤R) {C : ℝ≥0∞}
    (hC : let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹)
        S d (‖w‖^2)/Real.pi)<C)
    {D : Set ℂ} (hD : MeasurableSet D) (hRad : ∀ z∈D,‖z‖≤R) :
    ∀ᶠ n in atTop,∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
      (∫⁻ z in D,crossoverArcIntervalPinDensity (k n) z w d a)≤C*volume D := by
  filter_upwards [eventually_crossoverArcIntervalPinDensity_le_uniform_profiles
    hτ l k hl hk hLen hRatio w d hB hR hC] with n hn
  intro a ha
  calc
    _ ≤ ∫⁻ _z in D,C := lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem hD] with z hz using hn a ha z (hRad z hz))
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

end NHBandPoisson
