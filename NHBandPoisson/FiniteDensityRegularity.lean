module

public import NHBandPoisson.MeanSpectralDensity

/-! Pointwise positivity, finiteness, and continuity of the finite-box densities. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

private noncomputable def realSpectrumGaussianWeight (σ : ℝ≥0) (z : ℂ) (A : BandMatrix W ℓ) : ℝ :=
  ∑ j, circularGaussianDensityReal σ (z - orderedEigenvalues A j)

private theorem measurable_realSpectrumGaussianWeight (σ : ℝ≥0) (z : ℂ) :
    Measurable (realSpectrumGaussianWeight (W := W) (ℓ := ℓ) σ z) := by
  unfold realSpectrumGaussianWeight
  apply Finset.measurable_fun_sum
  intro j _
  exact (continuous_circularGaussianDensityReal σ).measurable.comp
    (measurable_const.sub (measurable_orderedEigenvalues.eval (a := j)))

private theorem realSpectrumGaussianWeight_nonneg (σ : ℝ≥0) (z : ℂ) (A : BandMatrix W ℓ) :
    0 ≤ realSpectrumGaussianWeight σ z A :=
  Finset.sum_nonneg fun _ _ ↦ circularGaussianDensityReal_nonneg _ _

private theorem realSpectrumGaussianWeight_le (σ : ℝ≥0) (z : ℂ) (A : BandMatrix W ℓ) :
    realSpectrumGaussianWeight σ z A ≤
      (Fintype.card (Site W ℓ) : ℝ) * circularGaussianDensityReal σ 0 := by
  calc
    _ ≤ ∑ _ : Fin (Fintype.card (Site W ℓ)), circularGaussianDensityReal σ 0 :=
      Finset.sum_le_sum fun _ _ ↦ circularGaussianDensityReal_le_at_zero _ _
    _ = _ := by simp [nsmul_eq_mul]

private theorem integrable_realSpectrumGaussianWeight (ν : Measure (BandMatrix W ℓ)) [IsFiniteMeasure ν]
    (σ : ℝ≥0) (z : ℂ) : Integrable (realSpectrumGaussianWeight σ z) ν :=
  Integrable.of_bound (measurable_realSpectrumGaussianWeight σ z).aestronglyMeasurable _
    (ae_of_all _ fun A ↦ by
      rw [Real.norm_of_nonneg (realSpectrumGaussianWeight_nonneg σ z A)]
      exact realSpectrumGaussianWeight_le σ z A)

private theorem gaussianSpectrumDensity_eq_ofReal (ν : Measure (BandMatrix W ℓ)) [IsFiniteMeasure ν]
    {σ : ℝ≥0} (hσ : 0 < σ) (z : ℂ) :
    gaussianSpectrumDensity ν σ z = ENNReal.ofReal (∫ A, realSpectrumGaussianWeight σ z A ∂ν) := by
  unfold gaussianSpectrumDensity
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_realSpectrumGaussianWeight ν σ z)
    (ae_of_all _ fun A ↦ realSpectrumGaussianWeight_nonneg σ z A)]
  apply lintegral_congr
  intro A
  unfold spectrumGaussianWeight realSpectrumGaussianWeight
  simp_rw [circularGaussianDensity_eq_ofReal hσ]
  exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ circularGaussianDensityReal_nonneg _ _).symm

theorem continuous_gaussianSpectrumDensity_toReal (ν : Measure (BandMatrix W ℓ)) [IsFiniteMeasure ν]
    {σ : ℝ≥0} (hσ : 0 < σ) :
    Continuous (fun z ↦ (gaussianSpectrumDensity ν σ z).toReal) := by
  simp_rw [gaussianSpectrumDensity_eq_ofReal ν hσ,
    ENNReal.toReal_ofReal (integral_nonneg (fun A ↦ realSpectrumGaussianWeight_nonneg _ _ A))]
  apply continuous_of_dominated
    (bound := fun _ : BandMatrix W ℓ ↦ (Fintype.card (Site W ℓ) : ℝ) * circularGaussianDensityReal σ 0)
  · exact fun z ↦ (measurable_realSpectrumGaussianWeight σ z).aestronglyMeasurable
  · intro z
    exact ae_of_all _ fun A ↦ by
      rw [Real.norm_of_nonneg (realSpectrumGaussianWeight_nonneg σ z A)]
      exact realSpectrumGaussianWeight_le σ z A
  · exact integrable_const _
  · refine ae_of_all _ fun A ↦ ?_
    unfold realSpectrumGaussianWeight
    exact continuous_finsetSum _ fun j _ ↦ (continuous_circularGaussianDensityReal σ).comp
      (continuous_id.sub continuous_const)

theorem gaussianSpectrumDensity_ne_top (ν : Measure (BandMatrix W ℓ)) [IsFiniteMeasure ν]
    {σ : ℝ≥0} (hσ : 0 < σ) (z : ℂ) :
    gaussianSpectrumDensity ν σ z ≠ ∞ := by
  rw [gaussianSpectrumDensity_eq_ofReal ν hσ]
  exact ENNReal.ofReal_ne_top

theorem gaussianSpectrumDensity_le (ν : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure ν]
    {σ : ℝ≥0} (hσ : 0 < σ) (z : ℂ) :
    gaussianSpectrumDensity ν σ z ≤
      ENNReal.ofReal ((Fintype.card (Site W ℓ) : ℝ) * circularGaussianDensityReal σ 0) := by
  rw [gaussianSpectrumDensity_eq_ofReal ν hσ]
  apply ENNReal.ofReal_le_ofReal
  have h := integral_mono (integrable_realSpectrumGaussianWeight ν σ z)
    (integrable_const ((Fintype.card (Site W ℓ) : ℝ) * circularGaussianDensityReal σ 0))
    (realSpectrumGaussianWeight_le σ z)
  simpa using h

theorem gaussianSpectrumDensity_pos (ν : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure ν]
    (hW : 0 < W) (hℓ : 0 < ℓ) {σ : ℝ≥0} (hσ : 0 < σ) (z : ℂ) :
    0 < gaussianSpectrumDensity ν σ z := by
  let G (A : BandMatrix W ℓ) := spectrumGaussianWeight σ (A,z)
  have hG : Measurable G := by
    unfold G spectrumGaussianWeight
    apply Finset.measurable_fun_sum
    intro j _
    exact (measurable_circularGaussianDensity σ).comp
      (measurable_const.sub (measurable_orderedEigenvalues.eval (a := j)))
  let j : Fin (Fintype.card (Site W ℓ)) := ⟨0, by rw [card_site]; exact Nat.mul_pos hW hℓ⟩
  have hP (A : BandMatrix W ℓ) : 0 < G A := by
    have hρ : 0 < circularGaussianDensity σ (z - orderedEigenvalues A j) := by
      rw [circularGaussianDensity_eq_radial hσ]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact hρ.trans_le (Finset.single_le_sum
      (f := fun k ↦ circularGaussianDensity σ (z - orderedEigenvalues A k)) (fun _ _ ↦ zero_le)
      (Finset.mem_univ j))
  have hs : Function.support G = Set.univ := by
    ext A
    exact iff_of_true (hP A).ne' (Set.mem_univ _)
  change 0 < ∫⁻ A, G A ∂ν
  rw [lintegral_pos_iff_support hG, hs]
  simp

theorem continuous_finiteRingDensity_toReal (hW : 0 < W) (hℓ : 0 < ℓ) :
    Continuous (fun z ↦ (finiteRingDensity W ℓ z).toReal) := by
  simp_rw [finiteRingDensity, ENNReal.toReal_mul]
  exact continuous_const.mul (continuous_gaussianSpectrumDensity_toReal _ (traceShiftVariance_pos hW hℓ))

theorem continuous_finiteOpenDensity_toReal (hW : 0 < W) (hℓ : 0 < ℓ) :
    Continuous (fun z ↦ (finiteOpenDensity W ℓ z).toReal) := by
  simp_rw [finiteOpenDensity, ENNReal.toReal_mul]
  exact continuous_const.mul (continuous_gaussianSpectrumDensity_toReal _ (traceShiftVariance_pos hW hℓ))

end NHBandPoisson
