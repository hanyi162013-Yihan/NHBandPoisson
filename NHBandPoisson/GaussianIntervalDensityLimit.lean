module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Gaussian mass per unit length on shrinking intervals converges
to the density at the common limit of their endpoints. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 5000000 in
theorem tendsto_gaussianReal_interval_mass_div_length
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 c)) (hab : ∀ n, a n < b n) :
    Tendsto (fun n ↦ (gaussianReal m v).real (Ioc (a n) (b n))/(b n-a n)) atTop
      (𝓝 (gaussianPDFReal m v c)) := by
  let g := gaussianPDFReal m v
  have hG : Continuous g := by
    unfold g
    rw [gaussianPDFReal_def]
    fun_prop
  have hInt : Integrable g := integrable_gaussianPDFReal m v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hD⟩ := Metric.continuousAt_iff.mp hG.continuousAt (ε/2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp ha r hr,Metric.tendsto_nhds.mp hb r hr] with n hA hB
  let I := Ioc (a n) (b n)
  let ℓ := b n-a n
  have hℓ : 0 < ℓ := sub_pos.mpr (hab n)
  have hI : MeasurableSet I := measurableSet_Ioc
  have hV : volume I ≠ ∞ := by dsimp [I]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hVol : volume.real I = ℓ := by
    dsimp [I,ℓ]
    rw [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (hab n).le)]
  have hX (x : ℝ) (hx : x ∈ I) : |g x-g c| < ε/2 := by
    rw [Real.dist_eq] at hA hB
    have hA' := abs_lt.mp hA
    have hB' := abs_lt.mp hB
    have h₁ : a n < x := hx.1
    have h₂ : x ≤ b n := hx.2
    have hC : dist x c < r := by
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    exact hD hC
  have hLo : ℓ*(g c-ε/2) ≤ ∫ x in I, g x := by
    have h := setIntegral_mono_on (integrableOn_const hV) hInt.integrableOn hI
      (fun x hx ↦ show g c-ε/2 ≤ g x from by linarith [(abs_lt.mp (hX x hx)).1])
    rwa [setIntegral_const,smul_eq_mul,hVol] at h
  have hHi : (∫ x in I, g x) ≤ ℓ*(g c+ε/2) := by
    have h := setIntegral_mono_on hInt.integrableOn (integrableOn_const hV) hI
      (fun x hx ↦ show g x ≤ g c+ε/2 from by linarith [(abs_lt.mp (hX x hx)).2])
    rwa [setIntegral_const,smul_eq_mul,hVol] at h
  have hEq : (gaussianReal m v).real I = ∫ x in I, g x := by
    rw [measureReal_def,gaussianReal_apply_eq_integral m hv,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg m v))]
  change dist ((gaussianReal m v).real I/ℓ) (g c) < ε
  rw [hEq,Real.dist_eq]
  have hLo' : g c-ε/2 ≤ (∫ x in I, g x)/ℓ := (le_div_iff₀ hℓ).mpr (by rwa [mul_comm])
  have hHi' : (∫ x in I, g x)/ℓ ≤ g c+ε/2 := (div_le_iff₀ hℓ).mpr (by rwa [mul_comm])
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem tendsto_gaussianReal_open_interval_mass_div_length
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 c)) (hab : ∀ n, a n < b n) :
    Tendsto (fun n ↦ (gaussianReal m v).real (Ioo (a n) (b n))/(b n-a n)) atTop
      (𝓝 (gaussianPDFReal m v c)) := by
  apply (tendsto_gaussianReal_interval_mass_div_length m hv ha hb hab).congr
  intro n
  have hNull : gaussianReal m v {b n} = 0 :=
    gaussianReal_absolutelyContinuous m hv (measure_singleton (b n))
  rw [measureReal_congr (Ioo_ae_eq_Ioc' hNull)]

end NHBandPoisson
