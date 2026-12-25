module

public import CrossoverArcSpatialCalibration
public import NHBandPoisson.CrossoverArcCompanionRotation

/-! A fixed-mark calibration bounds the actual integrated companion
moment on the entire Jensen circle. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

variable {l : ℕ}

theorem measurable_crossoverArcIntervalPinGauge (d : unitInterval) (a : Fin (l+1)→ℂ) :
    Measurable (crossoverArcIntervalPinGauge d a) := by
  unfold crossoverArcIntervalPinGauge
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  unfold crossoverArcIntervalPinProfile
  split_ifs
  fun_prop

theorem crossoverArcIntervalPinGauge_mul (d : unitInterval) (a : Fin (l+1)→ℂ) (c z : ℂ) :
    crossoverArcIntervalPinGauge d (fun i ↦ c*a i) (c*z)=c*crossoverArcIntervalPinGauge d a z := by
  unfold crossoverArcIntervalPinGauge
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [crossoverArcIntervalPinProfile,hi,mul_add]

def crossoverArcIntervalWindowCompanionMoment (k : ℕ) (w : ℂ) (d : unitInterval)
    (a : Fin (l+1)→ℂ) (D : Set ℂ) : ℝ≥0∞ :=
  let A := crossoverArcDiscreteInterval l d
  let ε : ℂ := crossoverArcIntervalMicroscopicScale l k
  let ψ := D.indicator (fun _ ↦ (1:ℝ≥0∞))
  ∫⁻ X : BandMatrix (1+k) (l+1),
    (∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
      crossoverRingArcGaugedCompanionMark A a ε w (crossoverArcIntervalPinGauge d a) ψ (X,z))
    ∂matrixLaw (1+k) (l+1)

theorem crossoverArcIntervalWindowCompanionMoment_le_pinDensity (k : ℕ) (w : ℂ)
    (d : unitInterval) (a : Fin (l+1)→ℂ) {D : Set ℂ} (hD : MeasurableSet D) :
    crossoverArcIntervalWindowCompanionMoment k w d a D≤
      ∫⁻ z in D,crossoverArcIntervalPinDensity k z w d a := by
  let m := l+(l+1)*k
  let h : (l+1)*(1+k)=m+1 := by dsimp only [m]; ring
  let A := crossoverArcDiscreteInterval l d
  let ε : ℂ := crossoverArcIntervalMicroscopicScale l k
  let b := crossoverArcIntervalPinGauge d a
  let ψ := D.indicator (fun _ ↦ (1:ℝ≥0∞))
  have hε : ε≠0 := Complex.ofReal_ne_zero.mpr (by
    unfold crossoverArcIntervalMicroscopicScale
    positivity)
  have hψ : Measurable ψ := measurable_const.indicator hD
  have hψ₀ (z : ℂ) : ψ z≠⊤ := by by_cases hz : z∈D <;> simp [ψ,hz]
  refine (lintegral_crossoverRingArcGaugedCompanion_le_density h (Nat.add_comm 1 m)
    A a hε w b (measurable_crossoverArcIntervalPinGauge d a) ψ hψ hψ₀).trans ?_
  rw [← lintegral_indicator hD]
  apply le_of_eq
  apply lintegral_congr
  intro z
  by_cases hz : z∈D <;> simp [ψ,hz,crossoverArcIntervalPinDensity,A,b,ε]

theorem crossoverArcIntervalWindowCompanionMoment_rotate (k : ℕ) (w : ℂ)
    (d : unitInterval) (a : Fin (l+1)→ℂ) {D : Set ℂ} (hD : MeasurableSet D)
    {c : ℂ} (hc : ‖c‖₊=1) :
    crossoverArcIntervalWindowCompanionMoment k (c*w) d (fun i ↦ c*a i)
      ((fun z : ℂ ↦ c⁻¹*z) ⁻¹' D)=crossoverArcIntervalWindowCompanionMoment k w d a D := by
  let ψ := D.indicator (fun _ ↦ (1:ℝ≥0∞))
  let b := crossoverArcIntervalPinGauge d a
  have hψ : Measurable ψ := measurable_const.indicator hD
  have hc₀ : c≠0 := by intro h; simp [h] at hc
  have hG : (fun z : ℂ ↦ c*b (c⁻¹*z))=crossoverArcIntervalPinGauge d (fun i ↦ c*a i) := by
    funext z
    rw [← crossoverArcIntervalPinGauge_mul,← mul_assoc,mul_inv_cancel₀ hc₀,one_mul]
  have hI : (fun z : ℂ ↦ ψ (c⁻¹*z))=
      ((fun z : ℂ ↦ c⁻¹*z) ⁻¹' D).indicator (fun _ ↦ (1:ℝ≥0∞)) := by
    funext z
    by_cases hz : c⁻¹*z∈D <;> simp [ψ,hz]
  have h := lintegral_crossoverRingArcGaugedCompanion_rotate (W:=1+k)
    (crossoverArcDiscreteInterval l d) a (crossoverArcIntervalMicroscopicScale l k : ℂ) w hc
    b (measurable_crossoverArcIntervalPinGauge d a) ψ hψ
  dsimp only at h
  rw [hG,hI] at h
  exact h

theorem eventually_crossoverArcIntervalWindowCompanionMoment_le_sphere
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) {r B R : ℝ} (hr : 0<r) (hB : 0≤B) (hR : 0≤R) {C : ℝ≥0∞}
    (hC : let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹)
        S d (r^2)/Real.pi)<C)
    {D : Set ℂ} (hD : MeasurableSet D) (hRad : ∀ z∈D,‖z‖≤R) :
    ∀ᶠ n in atTop,∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
      ∀ w∈sphere (0:ℂ) r,crossoverArcIntervalWindowCompanionMoment (k n) w d a D≤C*volume D := by
  let w₀ : ℂ := r
  have hw₀ : w₀≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hn₀ : ‖w₀‖=r := by simp [w₀,abs_of_pos hr]
  have hC₀ : let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹)
        S d (‖w₀‖^2)/Real.pi)<C := by simpa only [hn₀] using hC
  filter_upwards [eventually_crossoverArcIntervalPinDensity_le_uniform_profiles
    hτ l k hl hk hLen hRatio w₀ d hB hR hC₀] with n hn
  intro a ha w hw
  have hnw : ‖w‖=r := by simpa only [mem_sphere,dist_zero_right] using hw
  let c := w₀/w
  have hc : ‖c‖=1 := by rw [norm_div,hn₀,hnw,div_self hr.ne']
  have hc' : ‖c‖₊=1 := NNReal.eq hc
  have hc₀ : c≠0 := by rw [← norm_ne_zero_iff,hc]; norm_num
  have hw₁ : w≠0 := by rw [← norm_ne_zero_iff,hnw]; exact hr.ne'
  have hcw : c*w=w₀ := div_mul_cancel₀ _ hw₁
  let D' := (fun z : ℂ ↦ c⁻¹*z) ⁻¹' D
  have hD' : MeasurableSet D' := (measurable_id.const_mul _) hD
  have hRad' (z : ℂ) (hz : z∈D') : ‖z‖≤R := by
    have h := hRad (c⁻¹*z) hz
    simpa only [norm_mul,norm_inv,hc,inv_one,one_mul] using h
  have hVol : volume D'=volume D := by
    have h := lintegral_complex_mul_left_scaling c hc₀ (D'.indicator (fun _ ↦ (1:ℝ≥0∞)))
    rw [hc,one_pow,ENNReal.ofReal_one,one_mul,lintegral_indicator_const hD',one_mul] at h
    rw [h,← one_mul (volume D),← lintegral_indicator_const hD]
    apply lintegral_congr
    intro z
    have hz : c*z∈D' ↔ z∈D := by
      change c⁻¹*(c*z)∈D ↔ z∈D
      rw [← mul_assoc,inv_mul_cancel₀ hc₀,one_mul]
    by_cases hmem : z∈D <;> simp [hmem,hz]
  rw [← crossoverArcIntervalWindowCompanionMoment_rotate (k n) w d a hD hc',hcw,← hVol]
  refine (crossoverArcIntervalWindowCompanionMoment_le_pinDensity _ _ _ _ hD').trans ?_
  calc
    _ ≤ ∫⁻ _z in D',C := lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem hD'] with z hz
      exact hn _ (fun i ↦ by simpa only [norm_mul,hc,one_mul] using ha i) z (hRad' z hz))
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

end NHBandPoisson
