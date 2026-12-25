module

public import NHBandPoisson.SmallPowerContraction
public import NHBandPoisson.PositiveDensityMoments

/-! A uniform small log-density change on the central region determines
the first-order change of mass when both exterior integrals are negligible. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_density_sub_of_centralLogExpansion
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (μ : (n : ℕ) → Measure (X n))
    (f d : (n : ℕ) → X n → ℝ) (U : (n : ℕ) → Set (X n)) (hU : ∀ n, MeasurableSet (U n))
    (Z p : ℕ → ℝ) (hZ : ∀ n, 0 < Z n) (hp : ∀ n, 0 < p n) (hp₀ : Tendsto p atTop (𝓝 0))
    (hf₀ : ∀ n x, 0 < f n x) (hd₀ : ∀ n x, 0 < d n x)
    (hI : ∀ᶠ n in atTop, Integrable (f n) (μ n) ∧ Integrable (d n) (μ n))
    (hdMass : Tendsto (fun n ↦ (∫ x, d n x ∂μ n) / Z n) atTop (𝓝 1))
    (hfTail : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, f n x ∂μ n) / Z n / p n) atTop (𝓝 0))
    (hdTail : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, d n x ∂μ n) / Z n / p n) atTop (𝓝 0))
    {l : ℝ} (hLocal : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ U n,
      |Real.log (f n x) - Real.log (d n x) - l * p n| ≤ ε * p n) :
    Tendsto (fun n ↦ ((∫ x, f n x ∂μ n) - (∫ x, d n x ∂μ n)) / Z n / p n) atTop (𝓝 l) := by
  have hdTail' : Tendsto (fun n ↦ (∫ x in (U n)ᶜ, d n x ∂μ n) / Z n) atTop (𝓝 0) := by
    have h := hdTail.mul hp₀
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    rw [div_mul_cancel₀ _ (hp n).ne']
  have hCenterMass : Tendsto (fun n ↦ (∫ x in U n, d n x ∂μ n) / Z n) atTop (𝓝 1) := by
    have h := hdMass.sub hdTail'
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hI] with n hn
    rw [← sub_div, ← integral_add_compl (hU n) hn.2, add_sub_cancel_right]
  let J (n : ℕ) := ((∫ x in U n, f n x ∂μ n) - (∫ x in U n, d n x ∂μ n)) / Z n / p n
  have hJ : Tendsto J atTop (𝓝 l) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hPP : Tendsto p atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hp₀, Eventually.of_forall hp⟩
    have hLow := ((tendsto_expSlope_right (l - ε / 2)).comp hPP).mul hCenterMass
    have hHigh := ((tendsto_expSlope_right (l + ε / 2)).comp hPP).mul hCenterMass
    rw [mul_one] at hLow hHigh
    have hLo : l - ε < l - ε / 2 := by linarith only [hε]
    have hHi : l + ε / 2 < l + ε := by linarith only [hε]
    filter_upwards [hLow.eventually (Ioi_mem_nhds hLo), hHigh.eventually (Iio_mem_nhds hHi),
      hI, hLocal (ε / 2) (half_pos hε)] with n hlo hhi hn hLoc
    let A := ∫ x in U n, f n x ∂μ n
    let B := ∫ x in U n, d n x ∂μ n
    have hPair (x : X n) (hx : x ∈ U n) :
        Real.exp (p n * (l - ε / 2)) * d n x ≤ f n x ∧
          f n x ≤ Real.exp (p n * (l + ε / 2)) * d n x := by
      have he := abs_le.mp (hLoc x hx)
      have hL : p n * (l - ε / 2) + Real.log (d n x) ≤ Real.log (f n x) := by linarith only [he.1]
      have hU' : Real.log (f n x) ≤ p n * (l + ε / 2) + Real.log (d n x) := by linarith only [he.2]
      constructor
      · have h := Real.exp_le_exp.mpr hL
        rwa [Real.exp_add, Real.exp_log (hd₀ n x), Real.exp_log (hf₀ n x)] at h
      · have h := Real.exp_le_exp.mpr hU'
        rwa [Real.exp_add, Real.exp_log (hd₀ n x), Real.exp_log (hf₀ n x)] at h
    have hLoI : Real.exp (p n * (l - ε / 2)) * B ≤ A := by
      unfold A B
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hn.2.const_mul _).integrableOn hn.1.integrableOn (hU n) fun x hx ↦ (hPair x hx).1
    have hHiI : A ≤ Real.exp (p n * (l + ε / 2)) * B := by
      unfold A B
      rw [← integral_const_mul]
      exact setIntegral_mono_on hn.1.integrableOn (hn.2.const_mul _).integrableOn (hU n) fun x hx ↦ (hPair x hx).2
    have hlo' : l - ε < (Real.exp (p n * (l - ε / 2)) - 1) / p n * (B / Z n) := hlo
    have hhi' : (Real.exp (p n * (l + ε / 2)) - 1) / p n * (B / Z n) < l + ε := hhi
    have hLower : l - ε < J n := by
      refine hlo'.trans_le ?_
      change _ ≤ (A - B) / Z n / p n
      have h := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (sub_le_sub_right hLoI B) (hZ n).le) (hp n).le
      convert h using 1
      ring
    have hUpper : J n < l + ε := by
      refine lt_of_le_of_lt ?_ hhi'
      change (A - B) / Z n / p n ≤ _
      have h := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (sub_le_sub_right hHiI B) (hZ n).le) (hp n).le
      convert h using 1
      ring
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hLower], by linarith only [hUpper]⟩
  have h := (hJ.add hfTail).sub hdTail
  simp only [add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hI] with n hn
  change (((∫ x in U n, f n x ∂μ n) - (∫ x in U n, d n x ∂μ n)) / Z n / p n +
      (∫ x in (U n)ᶜ, f n x ∂μ n) / Z n / p n) -
      (∫ x in (U n)ᶜ, d n x ∂μ n) / Z n / p n =
    ((∫ x, f n x ∂μ n) - (∫ x, d n x ∂μ n)) / Z n / p n
  rw [← integral_add_compl (hU n) hn.1, ← integral_add_compl (hU n) hn.2]
  ring

end NHBandPoisson
