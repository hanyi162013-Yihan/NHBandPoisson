module

public import NHBandPoisson.OpenKacRiceDensityIdentity
public import NHBandPoisson.GaussianMixtureDensityComparison
public import NHBandPoisson.FiniteDensityRegularity

/-! Lemma 4.2 for the one-point density of the ordinary open path. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem finiteOpenDensity_local_variation (hW : 0<W) (hℓ : 0<ℓ)
    (z : ℂ) {R : ℝ} (hR : 0<R) (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let d (x : ℂ) := (finiteOpenDensity W ℓ x).toReal
    let avg := (∫ x in ball z R, d x)/(Real.pi*R^2)
    d z≤(8*Real.exp 24/3)*avg ∧
      |d (z+ζ)-d z|≤(992*Real.exp 24/3)*(‖ζ‖/R)*avg := by
  let i : Site W ℓ := (⟨0,hℓ⟩,⟨0,hW⟩)
  let d := finiteOpenDensity W ℓ
  let μ := expectedSpectrum (openMatrixLaw W ℓ)
  let : IsFiniteMeasure μ := by unfold μ expectedSpectrum; infer_instance
  have hN₀ : ((W*ℓ:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast (Nat.mul_pos hW hℓ).ne'
  have hN : (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)≠⊤ := ENNReal.inv_ne_top.mpr hN₀
  have hFin (w : ℂ) : d w≠⊤ :=
    ENNReal.mul_ne_top hN (gaussianSpectrumDensity_ne_top _ (traceShiftVariance_pos hW hℓ) w)
  have hInt : (∫⁻ w, d w)≠⊤ := by
    have h := lintegral_finiteOpenDensity_mul_test_eq hW hℓ (fun _ ↦ 1) measurable_const
    simp only [mul_one,lintegral_const,one_mul] at h
    unfold d
    rw [h]
    exact ENNReal.mul_ne_top hN (measure_ne_top μ _)
  exact finiteDensity_local_variation_of_gaussianHolomorphicMixture
    (openFiberMeasure i) (openFiberBaseWeight i) (openFiberCost i) (openFiberJacobian i)
    (measurable_openFiberBaseWeight i) (measurable_openFiberCost i) (measurable_openFiberJacobian_joint i)
    (differentiable_openFiberJacobian i) (fun _ ↦ openFiberSpectralCost_nonneg _)
    (by positivity : 0≤((W*ℓ:ℕ):ℝ)) (fun _ ↦ openFiberSpectralCost_le _)
    d (continuous_finiteOpenDensity_toReal hW hℓ) hFin hInt
    (ae_finiteOpenDensity_eq_openKacRiceDensity hW hℓ i) z hR hScale hζ

end NHBandPoisson
