module

public import NHBandPoisson.BulkWindowEigenlineLocalization
public import NHBandPoisson.OpenPoissonQuarterRootRate

/-! At the Poisson bandwidth, one can let the lost mass vanish while
the localization intervals still occupy a vanishing fraction of sites. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

def poissonLocalizationTolerance (W N : ℕ) : ℝ :=
  min (1/4) (Real.sqrt (Real.sqrt (poissonBandwidthRatio W N)))

theorem poissonBandwidthRatio_pos {W N : ℕ} (hW : 0<W) (hN : 1<N) :
    0<poissonBandwidthRatio W N := by
  unfold poissonBandwidthRatio
  have hLog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  exact div_pos (mul_pos (by exact_mod_cast hW) (Real.rpow_pos_of_pos hLog _)) (by positivity)

theorem poissonLocalizationTolerance_pos_lt_half {W N : ℕ} (hW : 0<W) (hN : 1<N) :
    0<poissonLocalizationTolerance W N ∧ poissonLocalizationTolerance W N<1/2 := by
  unfold poissonLocalizationTolerance
  exact ⟨lt_min (by norm_num) (Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (poissonBandwidthRatio_pos hW hN))),
    (min_le_left _ _).trans_lt (by norm_num)⟩

theorem tendsto_poissonLocalizationTolerance (W N : ℕ → ℕ)
    (h : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (N n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ poissonLocalizationTolerance (W n) (N n)) atTop (𝓝 0) := by
  have hRoot := h.sqrt.sqrt
  simp only [Real.sqrt_zero] at hRoot
  simpa only [poissonLocalizationTolerance,min_eq_right (by norm_num : (0:ℝ)≤1/4)] using
    (tendsto_const_nhds (x:= (1/4:ℝ))).min hRoot

theorem eventually_poissonLocalizationTolerance_pow_four (W N : ℕ → ℕ)
    (hW : ∀ n,0<W n) (hN : ∀ n,1<N n)
    (h : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (N n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,(poissonLocalizationTolerance (W n) (N n))^4=poissonBandwidthRatio (W n) (N n) := by
  have hRoot := h.sqrt.sqrt
  simp only [Real.sqrt_zero] at hRoot
  filter_upwards [(tendsto_order.mp hRoot).2 (1/4) (by norm_num)] with n hn
  rw [poissonLocalizationTolerance,min_eq_right hn.le]
  calc
    _=(Real.sqrt (Real.sqrt (poissonBandwidthRatio (W n) (N n)))^2)^2 := by ring
    _=_ := by rw [Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (poissonBandwidthRatio_pos (hW n) (hN n)).le]

set_option maxHeartbeats 1200000 in
theorem eventually_poissonLocalizationIntervalFraction_le_bandwidthRatio (W L : ℕ → ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {C : ℝ} (hC : 0≤C) :
    ∀ᶠ n in atTop,C*(W n:ℝ)*((W n:ℝ)+1)/(poissonLocalizationTolerance (W n) (W n*L n))^4/
      ((W n*L n:ℕ):ℝ)≤(2*C)*poissonBandwidthRatio (W n) (W n*L n) := by
  let N n := W n*L n
  have hN₁ n : 1<N n := by
    unfold N
    exact (by decide : 1<4).trans_le ((hL n).trans (Nat.le_mul_of_pos_left _ (Nat.succ_le_iff.mp (hW n))))
  have hPos n : 0<poissonBandwidthRatio (W n) (N n) := poissonBandwidthRatio_pos (hW n) (hN₁ n)
  have hLog : Tendsto (fun n ↦ Real.log (N n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [(hLog.eventually_ge_atTop 1),
    eventually_poissonLocalizationTolerance_pow_four W N (fun n ↦ hW n) hN₁ h] with n hLog₁ hPow
  let β := poissonBandwidthRatio (W n) (N n)
  have hWN : 1≤(W n:ℝ) := by exact_mod_cast hW n
  have hrN : 0<(N n:ℝ) := by exact_mod_cast zero_lt_one.trans (hN₁ n)
  have hQ : (W n:ℝ)*((W n:ℝ)+1)/(N n:ℝ) ≤ 2*β^2 := by
    calc
      _≤(2*(W n:ℝ)^2)/(N n:ℝ) := div_le_div_of_nonneg_right
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hWN) (Nat.cast_nonneg (α:=ℝ) (W n))]) hrN.le
      _≤2*singleCutBandwidthRatio (W n) (N n) := by
        unfold singleCutBandwidthRatio
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (sq_nonneg (W n:ℝ)) hLog₁) (by norm_num)) hrN.le
      _≤2*β^2 := mul_le_mul_of_nonneg_left
        (singleCutBandwidthRatio_le_poissonBandwidthRatio_sq _ _ hLog₁) (by norm_num)
  change C*(W n:ℝ)*((W n:ℝ)+1)/(poissonLocalizationTolerance (W n) (N n))^4/(N n:ℝ)≤(2*C)*β
  rw [hPow]
  calc
    _=C*((W n:ℝ)*((W n:ℝ)+1)/(N n:ℝ))/β := by
      change C*(W n:ℝ)*((W n:ℝ)+1)/β/(N n:ℝ)=_
      field_simp [(hPos n).ne',hrN.ne']
    _≤C*(2*β^2)/β := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hC) (hPos n).le
    _=(2*C)*β := by field_simp [(hPos n).ne']

theorem tendsto_poissonLocalizationIntervalFraction (W L : ℕ → ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {C : ℝ} (hC : 0≤C) :
    Tendsto (fun n ↦ C*(W n:ℝ)*((W n:ℝ)+1)/(poissonLocalizationTolerance (W n) (W n*L n))^4/
      ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) := by
  have hZero : Tendsto (fun n ↦ (2*C)*poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (2*C)
  exact squeeze_zero' (Eventually.of_forall fun n ↦ by positivity)
    (eventually_poissonLocalizationIntervalFraction_le_bandwidthRatio W L hW hL hN h hC) hZero

theorem radiusSq_mul_poissonLocalizationTolerance_le (W N : ℕ) {R : ℝ} (hR : 0≤R) :
    R^2*poissonLocalizationTolerance W N≤poissonObservationErrorScale W N (R+1) := by
  let T := R+1
  let γ := Real.sqrt (Real.sqrt (poissonBandwidthRatio W N))
  have hS : 1≤Real.sqrt (1+T) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤1+T by unfold T; linarith)
  change R^2*min (1/4) γ≤(1+T)^2*Real.sqrt (1+T)*γ
  calc
    _≤R^2*γ := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg R)
    _≤(1+T)^2*γ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hR (by unfold T; linarith) 2) (Real.sqrt_nonneg _)
    _≤_ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hS) (Real.sqrt_nonneg _)

theorem eventually_poissonWindowEigenlineFailures_le_of_growing
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)}
    {M : ∀ W L : ℕ,ℝ → Set (BandMatrix W L)} (hF : BulkWindowEigenlineLocalization μ M)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (R : ℕ → ℝ) (hR : ∀ n,0<R n)
    (hRad : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n+1)) atTop (𝓝 0)) :
    ∃ D≥0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ B⊆closedBall (0:ℂ) (R n),MeasurableSet B →
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      let ε := poissonLocalizationTolerance (W n) (W n*L n)
      (μ (W n) (L n)).real (eigenlineWindowFailures ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B)
        (M (W n) (L n) ε))≤D*poissonObservationErrorScale (W n) (W n*L n) (R n+1) := by
  obtain ⟨C,hC,b,hb,hF⟩ := hF δ hδ hδ' W L hW hL hN hScale
  refine ⟨C*Real.pi,mul_nonneg hC Real.pi_pos.le,?_⟩
  filter_upwards [hF,(tendsto_order.mp hRad).2 b hb] with n hn hSmall
  intro z hz B hB hBm s e
  have hW₀ := Nat.succ_le_iff.mp (hW n)
  have hN₁ : 1<W n*L n := (by decide : 1<4).trans_le ((hL n).trans (Nat.le_mul_of_pos_left _ hW₀))
  obtain ⟨he,he'⟩ := poissonLocalizationTolerance_pos_lt_half hW₀ hN₁
  have hUpper := hn (R n) (hR n) hSmall.le z hz B hB hBm e he he'
  have hArea : volume.real (closedBall (0:ℂ) (R n))=Real.pi*(R n)^2 := by
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (hR n).le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  have hMass : volume.real B≤Real.pi*(R n)^2 :=
    (measureReal_mono hB (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq hArea
  calc
    _≤C*e*volume.real B := hUpper
    _≤C*e*(Real.pi*(R n)^2) := mul_le_mul_of_nonneg_left hMass (mul_nonneg hC he.le)
    _=C*Real.pi*((R n)^2*e) := by ring
    _≤_ := mul_le_mul_of_nonneg_left
      (radiusSq_mul_poissonLocalizationTolerance_le _ _ (hR n).le) (mul_nonneg hC Real.pi_pos.le)

end NHBandPoisson
