module

public import NHBandPoisson.RingPinnedDensity
public import NHBandPoisson.FiniteDensityRegularity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The first moment of a bounded test in the unfolded periodic process
is given by the corresponding change of variables in the actual mean density. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem finiteRingDensity_ne_top (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) :
    finiteRingDensity W ℓ z ≠ ∞ := by
  have hN : ((W*ℓ:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.mul_pos hW hℓ).ne'
  unfold finiteRingDensity
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN)
    (gaussianSpectrumDensity_ne_top _ (traceShiftVariance_pos hW hℓ) z)

theorem expectedSpectrum_eq_density_of_lintegral_test
    (μ : Measure (BandMatrix W ℓ)) {d : ℂ → ℝ≥0∞} (hd : Measurable d)
    (hW : 0<W) (hℓ : 0<ℓ)
    (hTest : ∀ F : ℂ → ℝ≥0∞, Measurable F →
      (∫⁻ z, d z*F z)=(((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ z, F z ∂expectedSpectrum μ)) :
    expectedSpectrum μ =
      (volume : Measure ℂ).withDensity (fun z ↦ ((W*ℓ:ℕ):ℝ≥0∞)*d z) := by
  let N := ((W*ℓ:ℕ):ℝ≥0∞)
  have hN : N ≠ 0 := by
    unfold N
    exact_mod_cast (Nat.mul_pos hW hℓ).ne'
  have hNf : N ≠ ∞ := ENNReal.natCast_ne_top _
  apply Measure.ext_of_lintegral
  intro F hF
  have hD : Measurable (fun z ↦ N*d z) := hd.const_mul _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF]
  change _ = ∫⁻ z, (N*d z)*F z
  simp_rw [mul_assoc]
  have hM : Measurable (fun z ↦ d z*F z) := hd.mul hF
  rw [lintegral_const_mul _ hM]
  have he := hTest F hF
  change (∫⁻ z, d z*F z)=N⁻¹*(∫⁻ z, F z ∂expectedSpectrum μ) at he
  rw [he,← mul_assoc,ENNReal.mul_inv_cancel hN hNf,one_mul]

theorem expectedSpectrum_ring_eq_density (hW : 0<W) (hℓ : 0<ℓ) :
    expectedSpectrum (matrixLaw W ℓ) =
      (volume : Measure ℂ).withDensity (fun z ↦ ((W*ℓ:ℕ):ℝ≥0∞)*finiteRingDensity W ℓ z) :=
  expectedSpectrum_eq_density_of_lintegral_test _ ((measurable_gaussianSpectrumDensity _ _).const_mul _)
    hW hℓ (lintegral_finiteRingDensity_mul_test_eq hW hℓ)

private theorem integral_expectedSpectrum_bounded_real (μ : Measure (BandMatrix W ℓ))
    [IsFiniteMeasure μ] {f : ℂ → ℝ} (hf : Measurable f) (hB : ∀ w, ‖f w‖≤1) :
    (∫ w, f w ∂expectedSpectrum μ) = ∫ A, ∑ j, f (orderedEigenvalues A j) ∂μ := by
  let φ (j : Fin (Fintype.card (Site W ℓ))) := fun A : BandMatrix W ℓ ↦ orderedEigenvalues A j
  have hm (j : Fin (Fintype.card (Site W ℓ))) : Measurable (φ j) :=
    measurable_orderedEigenvalues.eval (a := j)
  have hI (j : Fin (Fintype.card (Site W ℓ))) : Integrable f (μ.map (φ j)) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hB)
  have hI' (j : Fin (Fintype.card (Site W ℓ))) : Integrable (fun A ↦ f (φ j A)) μ :=
    Integrable.of_bound (hf.comp (hm j)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun A ↦ hB _)
  change (∫ w, f w ∂∑ j, μ.map (φ j)) = ∫ A, ∑ j, f (φ j A) ∂μ
  rw [integral_finsetSum_measure (fun j _ ↦ hI j),integral_finsetSum _ (fun j _ ↦ hI' j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_map (hm j).aemeasurable hf.aestronglyMeasurable

/-- Expected unfolded count against a test valued in the unit interval. -/
theorem integral_unfoldedTest_eq_meanDensity (μ : Measure (BandMatrix W ℓ)) [IsFiniteMeasure μ]
    {density : ℂ → ℝ≥0∞} (hdensity : Measurable density) (hfinite : ∀ w,density w≠∞)
    (hspectrum : expectedSpectrum μ =
      (volume : Measure ℂ).withDensity (fun w ↦ ((W*ℓ:ℕ):ℝ≥0∞)*density w))
    {s : ℝ} (hs : 0<s) (z : ℂ) {f : ℂ → ℝ}
    (hf : Measurable f) (h₀ : ∀ w, 0≤f w) (h₁ : ∀ w, f w≤1) :
    (∫ A : BandMatrix W ℓ, ∑ j, f ((s:ℂ)*(orderedEigenvalues A j-z)) ∂μ) =
      (((W*ℓ:ℕ):ℝ)/s^2)*∫ u : ℂ, f u*(density (z+u/(s:ℂ))).toReal := by
  let g (w : ℂ) := f ((s:ℂ)*(w-z))
  let d (w : ℂ) := (density w).toReal
  let D (w : ℂ) := ((W*ℓ:ℕ):ℝ≥0∞)*density w
  let G (u : ℂ) := f u*d (z+u/(s:ℂ))
  have hg : Measurable g := hf.comp ((continuous_id.sub continuous_const).const_mul _).measurable
  have hgb (w : ℂ) : ‖g w‖≤1 := (Real.norm_of_nonneg (h₀ _)).trans_le (h₁ _)
  have hDm : Measurable D := hdensity.const_mul _
  have hdf : ∀ᵐ w : ℂ ∂volume, D w<∞ := Filter.Eventually.of_forall fun w ↦
    lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hfinite w))
  change (∫ A : BandMatrix W ℓ, ∑ j, g (orderedEigenvalues A j) ∂μ) =
    (((W*ℓ:ℕ):ℝ)/s^2)*(∫ u, G u)
  rw [← integral_expectedSpectrum_bounded_real (μ) hg hgb,
    hspectrum, integral_withDensity_eq_integral_toReal_smul hDm hdf]
  have hG (w : ℂ) : (D w).toReal • g w = ((W*ℓ:ℕ):ℝ)*G (s • (w-z)) := by
    unfold G g D
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,smul_eq_mul,Complex.real_smul]
    have hs₀ : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hInv : z+(s:ℂ)*(w-z)/(s:ℂ)=w := by field_simp; ring
    rw [hInv]
    ring
  simp_rw [hG]
  rw [integral_const_mul]
  have hShift : (∫ w : ℂ, G (s • (w-z))) = ∫ w : ℂ, G (s • w) := by
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (μ := (volume : Measure ℂ)) (fun w : ℂ ↦ G (s • w)) (-z)
  rw [hShift, Measure.integral_comp_smul_of_nonneg _ G s (hR := hs.le),
    Complex.finrank_real_complex,smul_eq_mul]
  ring

theorem integral_unfoldedRingTest_eq_meanDensity (hW : 0<W) (hℓ : 0<ℓ)
    {s : ℝ} (hs : 0<s) (z : ℂ) {f : ℂ → ℝ}
    (hf : Measurable f) (h₀ : ∀ w, 0≤f w) (h₁ : ∀ w, f w≤1) :
    (∫ A : BandMatrix W ℓ, ∑ j, f ((s:ℂ)*(orderedEigenvalues A j-z)) ∂matrixLaw W ℓ) =
      (((W*ℓ:ℕ):ℝ)/s^2)*∫ u : ℂ, f u*(finiteRingDensity W ℓ (z+u/(s:ℂ))).toReal :=
  integral_unfoldedTest_eq_meanDensity _ ((measurable_gaussianSpectrumDensity _ _).const_mul _)
    (finiteRingDensity_ne_top hW hℓ) (expectedSpectrum_ring_eq_density hW hℓ) hs z hf h₀ h₁

end NHBandPoisson
