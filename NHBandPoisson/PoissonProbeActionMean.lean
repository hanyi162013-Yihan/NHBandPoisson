module

public import NHBandPoisson.PoissonProbeAction

/-! Integrating the replacement action against the Gaussian row gives
a bound of order A⁻². The slice weight absorbs the displacement term. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

variable {W n : ℕ}

def poissonActionMean (i : Site W n) (A : ℝ) (q : ℂ × BandMatrix W n) :=
  let v := poissonProbeVariance i q.2 q.1
  ENNReal.ofReal (2 / (A ^ 2 * v) * (‖q.1‖ ^ 2 + v))

theorem measurable_poissonActionMean (i : Site W n) (A : ℝ) :
    Measurable (poissonActionMean i A) := by
  let e : OpenRowColumns i ↪ Site W n := Function.Embedding.subtype _
  have hswap : Measurable (fun p : ℂ × BandMatrix W n ↦ (p.2,p.1)) := measurable_swap
  have hm := (measurable_gaussianRowSpectralVariance ((6 * (W : ℝ≥0))⁻¹) i e).comp hswap
  have hv : Measurable (fun q : ℂ × BandMatrix W n ↦ poissonProbeVariance i q.2 q.1) := by
    unfold poissonProbeVariance
    exact hm
  exact ENNReal.measurable_ofReal.comp ((measurable_const.div (measurable_const.mul hv)).mul
    ((measurable_fst.norm.pow_const 2).add hv))

theorem measurable_poissonActionCharge (i : Site W n) (A : ℝ) (q : ℂ × BandMatrix W n) :
    Measurable (poissonActionCharge i A q) :=
  measurable_const.mul (measurable_const.add (ENNReal.measurable_ofReal.comp
    ((continuous_gaussianRowAction _).measurable.norm.pow_const 2)))

theorem lintegral_poissonProbeAction_sq (i : Site W n) (X : BandMatrix W n) (z : ℂ) :
    (∫⁻ b, ENNReal.ofReal (‖gaussianRowAction (poissonProbeCoefficients i X z) b‖ ^ 2)
      ∂poissonProbeRowLaw i) = ENNReal.ofReal (poissonProbeVariance i X z) := by
  let a := poissonProbeCoefficients i X z
  let σ := (6 * (W : ℝ≥0))⁻¹
  let τ := gaussianRowActionVariance σ a
  let f (z : ℂ) := ENNReal.ofReal (‖z‖ ^ 2)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_id.norm.pow_const 2)
  have hmap : (poissonProbeRowLaw i).map (gaussianRowAction a) = circularGaussian τ :=
    map_gaussianRowAction_circularGaussian σ a
  have hi : Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) (circularGaussian τ) :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp
      (memLp_two_id_circularGaussian τ)
  change (∫⁻ b, f (gaussianRowAction a b) ∂poissonProbeRowLaw i) = ENNReal.ofReal (2 * (τ : ℝ))
  rw [← lintegral_map hf (continuous_gaussianRowAction a).measurable,hmap]
  unfold f
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _),
    integral_norm_sq_circularGaussian]

theorem lintegral_poissonActionCharge (i : Site W n) (A : ℝ) (q : ℂ × BandMatrix W n) :
    (∫⁻ b, poissonActionCharge i A q b ∂poissonProbeRowLaw i) = poissonActionMean i A q := by
  have hv : 0 ≤ poissonProbeVariance i q.2 q.1 := by
    unfold poissonProbeVariance gaussianRowSpectralVariance
    positivity
  unfold poissonActionCharge poissonActionMean
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one,lintegral_poissonProbeAction_sq,
    ← ENNReal.ofReal_add (sq_nonneg _) hv,← ENNReal.ofReal_mul (by positivity)]

private theorem poissonActionMean_factor {v A : ℝ} (hv : 0 < v) (hA : 0 < A) (z : ℂ) :
    Real.exp (-‖z‖ ^ 2 / v) / Real.pi * (2 / (A ^ 2 * v) * (‖z‖ ^ 2 + v)) ≤
      2 / (Real.pi * A ^ 2) := by
  have he := Real.add_one_le_exp (‖z‖ ^ 2 / v)
  rw [neg_div,Real.exp_neg]
  have hex := Real.exp_pos (‖z‖ ^ 2 / v)
  field_simp
  field_simp at he
  linarith

theorem poissonActionMean_marked_le (hW : 0 < W) (i : Site W n) {A : ℝ} (hA : 0 < A) (z : ℂ) :
    boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (poissonActionMean i A) z ≤
      ENNReal.ofReal (2 / (Real.pi * A ^ 2)) := by
  let P : BoxEntrySupport W n := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let μ := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  refine le_trans (b := ∫⁻ _y, ENNReal.ofReal (2 / (Real.pi * A ^ 2)) ∂μ) ?_
    (by rw [lintegral_const,measure_univ,mul_one])
  apply lintegral_mono
  intro y
  let Y := assembleBoxRowExterior P i y
  let v := poissonProbeVariance i Y z
  have hv : 0 < v := poissonProbeVariance_pos hW i Y z
  unfold gaussianRowMarkedIntensity poissonActionMean poissonProbeVariance
  simp only [gaussianRowSpectralVariance_addGaussianRow,lintegral_const,measure_univ,mul_one]
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (poissonActionMean_factor hv hA z)

end NHBandPoisson
