module

public import NHBandPoisson.PoissonDirectionRingRisk
public import NHBandPoisson.GaussianRowWeightStability

/-! Cancel the missing-row likelihood by evaluating the corrected test
on the Gaussian replacement matrix. This identity holds pointwise
in the spectral parameter. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix NNReal

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


variable {W : ℕ}

private theorem cancel_scalar (t : ℝ) (a : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-t)/Real.pi)*(ENNReal.ofReal (Real.exp t)*a) =
      ENNReal.ofReal Real.pi⁻¹ * a := by
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have he : (Real.exp (-t)/Real.pi)*Real.exp t = Real.pi⁻¹ := by
    rw [div_mul_eq_mul_div,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_div]
  rw [he]

set_option maxHeartbeats 800000 in
theorem cancel_point (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (c : ℝ) (z : ℂ)
    (f : ℂ → ℝ≥0∞) (A : BandMatrix W ℓ) (ξ : BoxRowColumns (support W ℓ) i → ℂ) :
    boxPinnedMarkedIntegrand (support W ℓ) i z (matrixTest i c f) A ξ =
      (event i c z).indicator (fun _ ↦ ENNReal.ofReal Real.pi⁻¹ * f z) A := by
  let e := Function.Embedding.subtype (fun j ↦ support W ℓ (i,j))
  let v := pinnedRowCandidate A z i
  have hv : gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z i e =
      neighborhoodMass v i.1 / (3*(W:ℝ)) := by
    rw [gaussianRowSpectralVariance_eq_rowNorm_sq hW,gaussianRowNorm_sq]
    exact congrArg (· / (3*(W:ℝ))) (rowSupportMass_eq_neighborhoodMass hW (by omega) i v)
  change ENNReal.ofReal (Real.exp (-‖z‖^2 /
    gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z i e) / Real.pi) *
      rowTest i c f (z,pinnedRowCandidate (gaussianPinnedBoxMatrix (support W ℓ) A z i ξ) z i) = _
  rw [pinnedRowCandidate_gaussianPinnedBoxMatrix,hv,neg_div]
  unfold rowTest
  by_cases h : A ∈ event i c z
  · rw [indicator_of_mem h]
    change (z,pinnedRowCandidate A z i) ∈ violation c at h
    rw [indicator_of_mem h]
    exact cancel_scalar (correction i z v) (f z)
  · rw [indicator_of_notMem h]
    change (z,pinnedRowCandidate A z i) ∉ violation c at h
    rw [indicator_of_notMem h,mul_zero]

set_option maxHeartbeats 800000 in
theorem cancel_row (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (c : ℝ) (z : ℂ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    boxRowMarkedDensity (support W ℓ) i (matrixTest i c f) z =
      ENNReal.ofReal Real.pi⁻¹ * (risk i c z * f z) := by
  let P := support W ℓ
  let μ := matrixLaw W ℓ
  let ν := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  let G (p : BandMatrix W ℓ × (BoxRowColumns P i → ℂ)) :=
    boxPinnedMarkedIntegrand P i z (matrixTest i c f) p.1 p.2
  have hG : Measurable G := measurable_boxPinnedMarkedIntegrand P i z (measurable_matrixTest i c hf)
  refine (boxRowMarkedDensity_eq_lintegral_pinnedBox P i z μ
    (matrixLaw_eq_map_splitBoxRow W ℓ i) (measurable_matrixTest i c hf)).trans ?_
  change (∫⁻ p,G p ∂μ.prod ν) = _
  rw [lintegral_prod _ hG.aemeasurable]
  have h (A) : (∫⁻ ξ,G (A,ξ) ∂ν) =
      (event i c z).indicator (fun _ ↦ ENNReal.ofReal Real.pi⁻¹ * f z) A := by
    refine (lintegral_congr fun ξ ↦ cancel_point hW hℓ i c z f A ξ).trans ?_
    rw [lintegral_const,measure_univ,mul_one]
  simp_rw [h]
  rw [lintegral_indicator (measurableSet_event i c z),setLIntegral_const]
  change ENNReal.ofReal Real.pi⁻¹ * f z * risk i c z = _
  ac_rfl

end NHBandPoisson.DirectionRing

