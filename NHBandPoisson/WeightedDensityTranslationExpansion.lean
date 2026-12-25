module

public import NHBandPoisson.FiniteDensityTranslationExpansion

/-! A log-density translation error may be averaged against the
tilted density before taking the first-order mass limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_density_sub_of_weightedLogExpansion
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (μ : (n : ℕ) → Measure (X n))
    (f d : (n : ℕ) → X n → ℝ) (U : (n : ℕ) → Set (X n)) (hU : ∀ n, MeasurableSet (U n))
    (Z p : ℕ → ℝ) (hZ : ∀ n, 0 < Z n) (hp : ∀ n, 0 < p n) (hp₀ : Tendsto p atTop (𝓝 0))
    (hf₀ : ∀ n x, 0 < f n x) (hd₀ : ∀ n x, 0 < d n x)
    (hI : ∀ᶠ n in atTop, Integrable (f n) (μ n) ∧ Integrable (d n) (μ n))
    (hfMass : Tendsto (fun n ↦ (∫ x, f n x ∂μ n) / Z n) atTop (𝓝 1))
    (hfTail : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, f n x ∂μ n) / Z n / p n) atTop (𝓝 0))
    (hdTail : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, d n x ∂μ n) / Z n / p n) atTop (𝓝 0))
    (φ : (n : ℕ) → X n → ℝ) (hφ₀ : ∀ n x, 0 ≤ φ n x)
    (hφI : ∀ᶠ n in atTop, Integrable (fun x ↦ d n x * φ n x) (μ n))
    (hφT : Tendsto (fun n ↦ (∫ x, d n x * φ n x ∂μ n) / Z n) atTop (𝓝 0))
    {l B : ℝ} (hB : 0 ≤ B)
    (hLocal : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ U n,
      |Real.log (f n x) - Real.log (d n x) - l * p n| ≤ (ε + B * φ n x) * p n ∧
        |Real.log (f n x) - Real.log (d n x) - l * p n| ≤ 1) :
    Tendsto (fun n ↦ ((∫ x, f n x ∂μ n) - ∫ x, d n x ∂μ n) / Z n / p n) atTop (𝓝 l) := by
  let s (n : ℕ) := Real.exp (-l * p n)
  let Δ (n : ℕ) (x : X n) := Real.log (f n x) - Real.log (d n x) - l * p n
  have hs (n : ℕ) : 0 < s n := Real.exp_pos _
  have hs₀ : Tendsto s atTop (𝓝 1) := by
    have h := hp₀.const_mul (-l)
    simp only [mul_zero] at h
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h
  have hMassD : ∀ᶠ n in atTop, (∫ x in U n, d n x ∂μ n) / Z n ≤ 2 * Real.exp 2 := by
    have hP := hp₀.const_mul |l|
    rw [mul_zero] at hP
    filter_upwards [hP.eventually (Iio_mem_nhds zero_lt_one),
      hfMass.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hI, hLocal 1 zero_lt_one] with n hp' hf hn hLoc
    have hPoint (x : X n) (hx : x ∈ U n) : d n x ≤ Real.exp 2 * f n x := by
      have h := (abs_le.mp (hLoc x hx).2).1
      change -1 ≤ Real.log (f n x) - Real.log (d n x) - l * p n at h
      have hh := mul_le_mul_of_nonneg_right (neg_le_abs l) (hp n).le
      have hLog : Real.log (d n x) ≤ 2 + Real.log (f n x) := by linarith only [h, hh, hp']
      have hExp := Real.exp_le_exp.mpr hLog
      rwa [Real.exp_log (hd₀ n x), Real.exp_add, Real.exp_log (hf₀ n x)] at hExp
    have h := setIntegral_mono_on hn.2.integrableOn (hn.1.const_mul (Real.exp 2)).integrableOn (hU n) hPoint
    change _ ≤ ∫ x in U n, Real.exp 2 * f n x ∂μ n at h
    rw [integral_const_mul] at h
    have h' := setIntegral_le_integral (s := U n) hn.1 (ae_of_all _ fun x ↦ (hf₀ n x).le)
    have h'' := (div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le)) (hZ n).le)
    rw [mul_div_assoc] at h''
    exact h''.trans ((mul_le_mul_of_nonneg_left hf.le (Real.exp_pos _).le).trans_eq (mul_comm _ _))
  have hCenter : Tendsto (fun n ↦ (∫ x in U n, |d n x - s n * f n x| ∂μ n) / Z n / p n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (16 * Real.exp 2)
    have hδ : 0 < δ := by unfold δ; positivity
    let a := ε / (4 * (1 + B))
    have ha : 0 < a := by unfold a; positivity
    filter_upwards [hI, hφI, hMassD, hφT.eventually (Iio_mem_nhds ha), hLocal δ hδ]
      with n hn hφn hMass hφ' hLoc
    have hPoint (x : X n) (hx : x ∈ U n) :
        |d n x - s n * f n x| ≤ (2 * p n) * (δ * d n x + B * (d n x * φ n x)) := by
      have hΔ : |Δ n x| ≤ 1 := (hLoc x hx).2
      have h := Real.abs_exp_sub_one_le hΔ
      have he : d n x * Real.exp (Δ n x) = s n * f n x := by
        unfold Δ s
        rw [Real.exp_sub, Real.exp_sub, Real.exp_log (hf₀ n x), Real.exp_log (hd₀ n x),
          show -l * p n = -(l * p n) by ring, Real.exp_neg]
        field_simp [(hd₀ n x).ne']
      rw [← he, ← mul_one_sub, abs_mul, abs_of_pos (hd₀ n x), abs_sub_comm]
      exact ((mul_le_mul_of_nonneg_left h (hd₀ n x).le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLoc x hx).1 (by norm_num)) (hd₀ n x).le)).trans_eq
        (by ring)
    have hAbsI : Integrable (fun x ↦ |d n x - s n * f n x|) (μ n) := (hn.2.sub (hn.1.const_mul _)).abs
    have hBoundI := ((hn.2.const_mul δ).add (hφn.const_mul B)).const_mul (2 * p n)
    have h := setIntegral_mono_on hAbsI.integrableOn hBoundI.integrableOn (hU n) hPoint
    change _ ≤ ∫ x in U n, (2 * p n) * (δ * d n x + B * (d n x * φ n x)) ∂μ n at h
    rw [integral_const_mul, integral_add (hn.2.const_mul δ).integrableOn (hφn.const_mul B).integrableOn,
      integral_const_mul, integral_const_mul] at h
    have hφL : (∫ x in U n, d n x * φ n x ∂μ n) / Z n ≤ a :=
      (div_le_div_of_nonneg_right
        (setIntegral_le_integral hφn (ae_of_all _ fun x ↦ mul_nonneg (hd₀ n x).le (hφ₀ n x))) (hZ n).le).trans hφ'.le
    have hTerm := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h (hZ n).le) (hp n).le
    have hCalc : ((2 * p n) * (δ * (∫ x in U n, d n x ∂μ n) + B * ∫ x in U n, d n x * φ n x ∂μ n)) /
        Z n / p n =
        2 * (δ * ((∫ x in U n, d n x ∂μ n) / Z n) + B * ((∫ x in U n, d n x * φ n x ∂μ n) / Z n)) := by
      field_simp [(hZ n).ne', (hp n).ne']
    rw [hCalc] at hTerm
    have hδR : δ * (2 * Real.exp 2) = ε / 8 := by
      unfold δ
      field_simp [Real.exp_ne_zero 2]
      ring
    have hAR : B * a ≤ ε / 4 := by
      unfold a
      calc
        _ = (ε / 4) * (B / (1 + B)) := by field_simp [show 1 + B ≠ 0 by positivity]
        _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = _ := mul_one _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (div_nonneg
      (integral_nonneg fun _ ↦ abs_nonneg _) (hZ n).le) (hp n).le)]
    exact hTerm.trans_lt (by
      have h := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hMass hδ.le)
        (mul_le_mul_of_nonneg_left hφL hB)) (by norm_num : (0 : ℝ) ≤ 2)
      rw [hδR] at h
      exact h.trans_lt (by linarith only [hAR, hε]))
  have hCent : Tendsto (fun n ↦ (∫ x in U n, (d n x - s n * f n x) ∂μ n) / Z n / p n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hCenter
    rw [abs_div, abs_div, abs_of_pos (hp n), abs_of_pos (hZ n)]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right abs_integral_le_integral_abs (hZ n).le) (hp n).le
  have hTail := hdTail.sub (hs₀.mul hfTail)
  simp only [mul_zero, sub_zero] at hTail
  have hΔ := hCent.add hTail
  simp only [add_zero] at hΔ
  have hDiff : Tendsto (fun n ↦ ((∫ x, d n x ∂μ n) - s n * (∫ x, f n x ∂μ n)) / Z n / p n) atTop (𝓝 0) := by
    refine hΔ.congr' ?_
    filter_upwards [hI] with n hn
    rw [integral_sub hn.2.integrableOn (hn.1.const_mul _).integrableOn, integral_const_mul,
      ← integral_add_compl (hU n) hn.1, ← integral_add_compl (hU n) hn.2]
    ring
  have hpp := tendsto_nhdsWithin_iff.mpr ⟨hp₀, Eventually.of_forall hp⟩
  have hSlope := ((tendsto_expSlope_right (-l)).comp hpp).mul hfMass
  have h := (hDiff.add hSlope).neg
  simp only [mul_one, zero_add, neg_neg] at h
  refine h.congr fun n ↦ ?_
  change -(((∫ x, d n x ∂μ n) - s n * (∫ x, f n x ∂μ n)) / Z n / p n +
    (Real.exp (p n * (-l)) - 1) / p n * ((∫ x, f n x ∂μ n) / Z n)) = _
  rw [mul_comm (p n) (-l)]
  change -(((∫ x, d n x ∂μ n) - s n * (∫ x, f n x ∂μ n)) / Z n / p n +
    (s n - 1) / p n * ((∫ x, f n x ∂μ n) / Z n)) = _
  ring

end NHBandPoisson
