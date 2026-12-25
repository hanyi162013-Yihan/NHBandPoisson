module

public import NHBandPoisson.TraceShiftLaw
public import NHBandPoisson.ScalarSpectrum

/-! Finite-box mean eigenvalue densities from the independent trace shift. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Expected spectral counting measure, with algebraic multiplicity. -/
noncomputable def expectedSpectrum (μ : Measure (BandMatrix W ℓ)) : Measure ℂ :=
  ∑ j : Fin (Fintype.card (Site W ℓ)), μ.map (fun A ↦ orderedEigenvalues A j)

theorem lintegral_expectedSpectrum (μ : Measure (BandMatrix W ℓ))
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂expectedSpectrum μ) = ∫⁻ A, ∑ j, F (orderedEigenvalues A j) ∂μ := by
  have hFj (j : Fin (Fintype.card (Site W ℓ))) :
      Measurable (fun A : BandMatrix W ℓ ↦ F (orderedEigenvalues A j)) :=
    hF.comp (measurable_orderedEigenvalues.eval (a := j))
  unfold expectedSpectrum
  rw [lintegral_finsetSum_measure, lintegral_finsetSum _ (fun j _ ↦ hFj j)]
  exact Finset.sum_congr rfl fun j _ ↦ lintegral_map hF (measurable_orderedEigenvalues.eval (a := j))

private theorem lintegral_translate_circularGaussian {σ : ℝ≥0} (hσ : 0 < σ)
    (w : ℂ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t, F (w + t) ∂circularGaussian σ) =
      ∫⁻ z, circularGaussianDensity σ (z - w) * F z := by
  have hT : Measurable (fun t : ℂ ↦ F (w + t)) := hF.comp (continuous_const.add continuous_id).measurable
  rw [circularGaussian_eq_withDensity hσ.ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity σ) hT]
  let H (z : ℂ) := circularGaussianDensity σ (z - w) * F z
  have hH : Measurable H := ((measurable_circularGaussianDensity σ).comp
    (continuous_id.sub continuous_const).measurable).mul hF
  refine (lintegral_congr (fun t : ℂ ↦ ?_)).trans
    ((measurePreserving_add_right (volume : Measure ℂ) w).lintegral_comp hH)
  change circularGaussianDensity σ t * F (w + t) = circularGaussianDensity σ (t + w - w) * F (t + w)
  rw [add_sub_cancel_right, add_comm w t]

noncomputable def spectrumGaussianWeight (σ : ℝ≥0) (p : BandMatrix W ℓ × ℂ) : ℝ≥0∞ :=
  ∑ j, circularGaussianDensity σ (p.2 - orderedEigenvalues p.1 j)

private theorem measurable_spectrumGaussianWeight (σ : ℝ≥0) :
    Measurable (spectrumGaussianWeight (W := W) (ℓ := ℓ) σ) := by
  unfold spectrumGaussianWeight
  apply Finset.measurable_fun_sum
  intro j _
  exact (measurable_circularGaussianDensity σ).comp
    (measurable_snd.sub ((measurable_orderedEigenvalues.eval (a := j)).comp measurable_fst))

/-- Density of the expected spectral count after an independent Gaussian
scalar shift. -/
noncomputable def gaussianSpectrumDensity (ν : Measure (BandMatrix W ℓ)) (σ : ℝ≥0) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ A, spectrumGaussianWeight σ (A,z) ∂ν

theorem measurable_gaussianSpectrumDensity (ν : Measure (BandMatrix W ℓ)) [SFinite ν] (σ : ℝ≥0) :
    Measurable (gaussianSpectrumDensity ν σ) :=
  (measurable_spectrumGaussianWeight σ).lintegral_prod_left'

theorem lintegral_expectedSpectrum_scalarShift (ν : Measure (BandMatrix W ℓ)) [SFinite ν]
    {σ : ℝ≥0} (hσ : 0 < σ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂expectedSpectrum (((circularGaussian σ).prod ν).map addScalarMatrix)) =
      ∫⁻ z, gaussianSpectrumDensity ν σ z * F z := by
  let G (A : BandMatrix W ℓ) := ∑ j, F (orderedEigenvalues A j)
  have hG : Measurable G := Finset.measurable_fun_sum _ fun j _ ↦ hF.comp
    (measurable_orderedEigenvalues.eval (a := j))
  rw [lintegral_expectedSpectrum _ hF]
  change (∫⁻ A, G A ∂((circularGaussian σ).prod ν).map addScalarMatrix) = _
  have hGA : Measurable (fun p : ℂ × BandMatrix W ℓ ↦ G (addScalarMatrix p)) :=
    hG.comp (continuous_addScalarMatrix W ℓ).measurable
  rw [lintegral_map hG (continuous_addScalarMatrix W ℓ).measurable, lintegral_prod_symm' _ hGA]
  have hInner (A : BandMatrix W ℓ) :
      (∫⁻ t, G (addScalarMatrix (t,A)) ∂circularGaussian σ) =
        ∫⁻ z, spectrumGaussianWeight σ (A,z) * F z := by
    have hEq (t : ℂ) : G (addScalarMatrix (t,A)) = ∑ j, F (orderedEigenvalues A j + t) :=
      sum_orderedEigenvalues_add_scalar A t F
    simp_rw [hEq]
    have hT (j : Fin (Fintype.card (Site W ℓ))) :
        Measurable (fun t : ℂ ↦ F (orderedEigenvalues A j + t)) :=
      hF.comp (continuous_const.add continuous_id).measurable
    rw [lintegral_finsetSum _ (fun j _ ↦ hT j)]
    simp_rw [lintegral_translate_circularGaussian hσ _ hF]
    have hZ (j : Fin (Fintype.card (Site W ℓ))) :
        Measurable (fun z ↦ circularGaussianDensity σ (z - orderedEigenvalues A j) * F z) :=
      ((measurable_circularGaussianDensity σ).comp (continuous_id.sub continuous_const).measurable).mul hF
    rw [← lintegral_finsetSum _ (fun j _ ↦ hZ j)]
    apply lintegral_congr
    intro z
    exact (Finset.sum_mul _ _ _).symm
  simp_rw [hInner]
  let H (p : BandMatrix W ℓ × ℂ) := spectrumGaussianWeight σ p * F p.2
  have hH : Measurable H := (measurable_spectrumGaussianWeight σ).mul (hF.comp measurable_snd)
  change (∫⁻ A, ∫⁻ z, H (A,z) ∂volume ∂ν) = _
  rw [lintegral_lintegral_swap hH.aemeasurable]
  apply lintegral_congr
  intro z
  have hR : Measurable (fun A : BandMatrix W ℓ ↦ spectrumGaussianWeight σ (A,z)) :=
    (measurable_spectrumGaussianWeight σ).comp (measurable_id.prodMk measurable_const)
  change (∫⁻ A, spectrumGaussianWeight σ (A,z) * F z ∂ν) = _
  exact lintegral_mul_const _ hR

theorem expectedSpectrum_scalarShift_eq_withDensity (ν : Measure (BandMatrix W ℓ)) [SFinite ν]
    {σ : ℝ≥0} (hσ : 0 < σ) :
    expectedSpectrum (((circularGaussian σ).prod ν).map addScalarMatrix) =
      volume.withDensity (gaussianSpectrumDensity ν σ) := by
  ext S hS
  let F : ℂ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hS
  rw [← one_mul (expectedSpectrum (((circularGaussian σ).prod ν).map addScalarMatrix) S),
    ← lintegral_indicator_const hS, lintegral_expectedSpectrum_scalarShift ν hσ hF, withDensity_apply _ hS,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ S
  · simp [F, hz]
  · simp [F, hz]

/-- Finite periodic-box mean density, divided by the scalar site count. -/
noncomputable def finiteRingDensity (W ℓ : ℕ) (z : ℂ) : ℝ≥0∞ :=
  (((W * ℓ : ℕ) : ℝ≥0∞)⁻¹) * gaussianSpectrumDensity (centeredRingLaw W ℓ) (traceShiftVariance W ℓ) z

/-- Finite ordinary-open-box mean density, with the same per-site normalization. -/
noncomputable def finiteOpenDensity (W ℓ : ℕ) (z : ℂ) : ℝ≥0∞ :=
  (((W * ℓ : ℕ) : ℝ≥0∞)⁻¹) * gaussianSpectrumDensity (centeredOpenLaw W ℓ) (traceShiftVariance W ℓ) z

/-- Definition 1.3 for the periodic ensemble. -/
theorem expectedSpectrum_matrixLaw_apply (hW : 0 < W) (hℓ : 0 < ℓ) {S : Set ℂ} (hS : MeasurableSet S) :
    expectedSpectrum (matrixLaw W ℓ) S = ((W * ℓ : ℕ) : ℝ≥0∞) * ∫⁻ z in S, finiteRingDensity W ℓ z := by
  rw [matrixLaw_eq_map_independentTraceShift hW hℓ,
    expectedSpectrum_scalarShift_eq_withDensity _ (traceShiftVariance_pos hW hℓ), withDensity_apply _ hS]
  unfold finiteRingDensity
  rw [lintegral_const_mul _ (measurable_gaussianSpectrumDensity _ _),
    ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.mul_pos hW hℓ).ne')
      (ENNReal.natCast_ne_top _), one_mul]

/-- The same identity for an ordinary open chain. -/
theorem expectedSpectrum_openMatrixLaw_apply (hW : 0 < W) (hℓ : 0 < ℓ) {S : Set ℂ} (hS : MeasurableSet S) :
    expectedSpectrum (openMatrixLaw W ℓ) S = ((W * ℓ : ℕ) : ℝ≥0∞) * ∫⁻ z in S, finiteOpenDensity W ℓ z := by
  rw [openMatrixLaw_eq_map_independentTraceShift hW hℓ,
    expectedSpectrum_scalarShift_eq_withDensity _ (traceShiftVariance_pos hW hℓ), withDensity_apply _ hS]
  unfold finiteOpenDensity
  rw [lintegral_const_mul _ (measurable_gaussianSpectrumDensity _ _),
    ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.mul_pos hW hℓ).ne')
      (ENNReal.natCast_ne_top _), one_mul]

end NHBandPoisson
