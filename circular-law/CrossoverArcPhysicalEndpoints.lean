module

public import CrossoverArcAbsoluteCalibration
public import NHBandPoisson.CrossoverArcShortTimeEndpoint
public import NHBandPoisson.CrossoverArcLargeTimeSinh

/-! Iterated small-aspect endpoint of the physical central interval density.
The aspect threshold works for all arc lengths and bounded marks. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology NNReal

namespace NHBandPoisson

theorem eventually_crossoverArcIntervalCenterDensity_smallAspect {Y ε : ℝ} (hε : 0<ε) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (l k : ℕ→ℕ), Tendsto l atTop atTop → Tendsto k atTop atTop →
      (∀ n,3≤l n+1) → Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ) →
      ∀ (w : ℂ), ‖w‖^2≤Y → ∀ (d : unitInterval) {B : ℝ}, 0≤B →
      ∀ᶠ n in atTop, ∀ a : Fin (l n+1)→ℂ, (∀ i,‖a i‖≤B) →
        dist (crossoverArcIntervalCenterDensity (k n) w d a).toReal
          ((d:ℝ)*Real.exp (d*‖w‖^2)/Real.pi)<ε := by
  let e (τ : ℝ) := Real.exp Y*(Real.exp ((3*τ/2)*Y/6)-1)/Real.pi
  have hc : Continuous e := by unfold e; fun_prop
  have he : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    simpa [e] using (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ))≤𝓝 0)
  filter_upwards [self_mem_nhdsWithin,he.eventually_lt_const (half_pos hε)] with τ (hτ : 0<τ) hsmall
  intro l k hl hk hLen hRatio w hw d B hB
  let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
  have hS : 0<S := by change 0<3*τ/2; positivity
  let M := crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2)
  have hD : dist (M/Real.pi) ((d:ℝ)*Real.exp (d*‖w‖^2)/Real.pi)≤e τ := by
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right (crossoverArcShortArcSecondMoment_circle_zeroTime_error hS d (sq_nonneg _) hw) Real.pi_pos.le
  filter_upwards [eventually_crossoverArcIntervalCenterDensity_uniform_profiles hτ l k hl hk hLen hRatio w d hB (half_pos hε)] with n hn
  intro a ha
  exact (dist_triangle _ (M/Real.pi) _).trans_lt (lt_of_lt_of_le (add_lt_add (hn a ha) (hD.trans_lt hsmall))
    (by linarith))

/-- The outer aspect threshold is uniform over every nonzero arc below the
specified half-period cutoff and every finite complex mark. -/
theorem eventually_crossoverArcIntervalCenterDensity_largeAspect {d₀ ε : ℝ} (hd₀ : 0≤d₀)
    (hd : d₀<1/2) (hε : 0<ε) :
    ∀ᶠ τ : ℝ in atTop, ∀ (l k : ℕ→ℕ), Tendsto l atTop atTop → Tendsto k atTop atTop →
      (∀ n,3≤l n+1) → Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ) →
      ∀ (w : ℂ) (d : unitInterval), 0<(d:ℝ) → (d:ℝ)≤d₀ → ∀ {B : ℝ}, 0≤B →
        let A := crossoverArcSinhMoment (3*τ/2) d (‖w‖^2) / Real.pi
        ∀ᶠ n in atTop, ∀ a : Fin (l n+1)→ℂ, (∀ i,‖a i‖≤B) →
          |(crossoverArcIntervalCenterDensity (k n) w d a).toReal/A-1|<ε := by
  have hTime : Tendsto (fun τ : ℝ ↦ 3*τ/2) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<3)).atTop_div_const (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),hTime.eventually
    (eventually_crossoverArcShortArcSecondMoment_largeTime hd₀ hd (half_pos hε))] with τ hτ htail
  intro l k hl hk hLen hRatio w d hdp hdd B hB A
  let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
  have hA : 0<A := div_pos (crossoverArcSinhMoment_pos hdp) Real.pi_pos
  let M := crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2)/Real.pi
  have hInv : Real.toNNReal ((3*τ/2)⁻¹)=S⁻¹ := by
    ext
    exact Real.coe_toNNReal _ (inv_nonneg.mpr S.coe_nonneg)
  have hOuter : |M/A-1|<ε/2 := by
    have h := htail hdp hdd (sq_nonneg ‖w‖)
    dsimp only [M,A]
    rw [div_div_div_cancel_right₀ Real.pi_ne_zero]
    rw [show (S:ℝ)=3*τ/2 from rfl]
    simpa only [hInv] using h
  filter_upwards [eventually_crossoverArcIntervalCenterDensity_uniform_profiles hτ l k hl hk
    hLen hRatio w d hB (mul_pos (half_pos hε) hA)] with n hn
  intro a ha
  let D := (crossoverArcIntervalCenterDensity (k n) w d a).toReal
  have hInner : |D/A-M/A|<ε/2 := by
    rw [← sub_div,abs_div,abs_of_pos hA,div_lt_iff₀ hA]
    exact (Real.dist_eq D M) ▸ hn a ha
  exact (abs_sub_le (D/A) (M/A) 1).trans_lt (by linarith only [hInner,hOuter])

end NHBandPoisson
