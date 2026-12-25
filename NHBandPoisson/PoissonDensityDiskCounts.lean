module

public import NHBandPoisson.CutDiskError
public import NHBandPoisson.OpenKacRiceDensityIdentity
public import NHBandPoisson.RingPinnedDensity

/-! Convert the per-site mean densities into expected disk and collar counts. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem expectedSpectrum_apply_eq_expected_count (μ : Measure (BandMatrix W ℓ))
    {S : Set ℂ} (hS : MeasurableSet S) :
    expectedSpectrum μ S =
      ∫⁻ A, ENNReal.ofReal (eigenvalueCountIn A S : ℝ) ∂μ := by
  classical
  let F : ℂ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS]
  change (∫⁻ z, F z ∂expectedSpectrum μ) = _
  rw [lintegral_expectedSpectrum _ hF]
  apply lintegral_congr
  intro A
  unfold F eigenvalueCountIn
  simp only [indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ENNReal.ofReal_natCast]

private theorem expectedSpectrum_disk_eq_density (μ : Measure (BandMatrix W ℓ))
    (d : ℂ → ℝ≥0∞) (hW : 0 < W) (hℓ : 0 < ℓ)
    (hD : ∀ F : ℂ → ℝ≥0∞, Measurable F → (∫⁻ w, d w*F w) =
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ w, F w ∂expectedSpectrum μ))
    (z : ℂ) (r : ℝ) :
    (∫⁻ A, ENNReal.ofReal (eigenvalueCountIn A (ball z r):ℝ) ∂μ) =
      ((W*ℓ:ℕ):ℝ≥0∞)*(∫⁻ w in ball z r, d w) := by
  classical
  let F : ℂ → ℝ≥0∞ := (ball z r).indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator measurableSet_ball
  have hI := hD F hF
  have he (w : ℂ) : d w * F w = (ball z r).indicator d w := by
    by_cases hw : w ∈ ball z r <;> simp [F,hw]
  simp_rw [he] at hI
  rw [lintegral_indicator measurableSet_ball] at hI
  have hInd : (∫⁻ w, F w ∂expectedSpectrum μ) = expectedSpectrum μ (ball z r) :=
    lintegral_indicator_one measurableSet_ball
  rw [hInd, expectedSpectrum_apply_eq_expected_count μ measurableSet_ball] at hI
  have hP : ((W*ℓ:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.mul_pos hW hℓ).ne'
  rw [hI, ← mul_assoc, ENNReal.mul_inv_cancel hP (ENNReal.natCast_ne_top _), one_mul]

theorem expectedOpenDiskCount_eq_density (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) (r : ℝ) :
    expectedOpenDiskCount W ℓ z r =
      ((W*ℓ:ℕ):ℝ≥0∞)*(∫⁻ w in ball z r, finiteOpenDensity W ℓ w) :=
  expectedSpectrum_disk_eq_density (openMatrixLaw W ℓ) (finiteOpenDensity W ℓ)
    hW hℓ (lintegral_finiteOpenDensity_mul_test_eq hW hℓ) z r

theorem expectedRingDiskCount_eq_density (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) (r : ℝ) :
    (∫⁻ A : BandMatrix W ℓ, ENNReal.ofReal (eigenvalueCountIn A (ball z r):ℝ) ∂matrixLaw W ℓ) =
      ((W*ℓ:ℕ):ℝ≥0∞)*(∫⁻ w in ball z r, finiteRingDensity W ℓ w) :=
  expectedSpectrum_disk_eq_density (matrixLaw W ℓ) (finiteRingDensity W ℓ)
    hW hℓ (lintegral_finiteRingDensity_mul_test_eq hW hℓ) z r

theorem expectedOpenDiskCount_le_of_pointwise_density
    (hW : 0 < W) (hℓ : 0 < ℓ) (z : ℂ) (r : ℝ) (C : ℝ≥0∞)
    (hC : ∀ w ∈ ball z r, finiteOpenDensity W ℓ w ≤ C) :
    expectedOpenDiskCount W ℓ z r ≤ ((W*ℓ:ℕ):ℝ≥0∞)*C*volume (ball z r) := by
  rw [expectedOpenDiskCount_eq_density hW hℓ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := ball z r) measurableSet_ball] with w hw
  exact hC w hw

theorem cutCollarExpectedDiskCount_le_of_pointwise_density {h : ℕ}
    (hW : 0 < W) (hh : 0 < h) (z : ℂ) (r : ℝ) (C : ℝ≥0∞)
    (hC₁ : ∀ w ∈ ball z r, finiteOpenDensity W (2*h+2*h) w ≤ C)
    (hC₂ : ∀ w ∈ ball z r, finiteOpenDensity W (2*h) w ≤ C) :
    cutCollarExpectedDiskCount W h z r ≤ ((8*W*h:ℕ):ℝ≥0∞)*C*volume (ball z r) := by
  have h₁ := expectedOpenDiskCount_le_of_pointwise_density hW (by omega) z r C hC₁
  have h₂ := expectedOpenDiskCount_le_of_pointwise_density hW (by omega) z r C hC₂
  unfold cutCollarExpectedDiskCount
  refine (add_le_add h₁ (add_le_add h₂ h₂)).trans_eq ?_
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
  congr 2
  push_cast
  ring

end NHBandPoisson
