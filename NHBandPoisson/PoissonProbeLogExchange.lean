module

public import NHBandPoisson.BoxRowMarkedMeasure
public import NHBandPoisson.PoissonProbeLogCost

/-! Interchange the marked spectral law and the logarithmic disk integral.
The spectral center z stays fixed as the derivative is tested at z + v. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix Classical

namespace NHBandPoisson

variable {W n : ℕ}

set_option maxHeartbeats 500000

theorem poissonProbeLog_disk_exchange (P : BoxEntrySupport W n) [DecidablePred P]
    (i : Site W n) (ρ A : ℝ) (z : ℂ) :
    Measurable (fun v : ℂ ↦ boxRowMarkedDensity P i (poissonProbeLogAverage i (v+z)) z) ∧
    boxRowMarkedDensity P i (poissonProbeLogCost i ρ A) z =
      (ENNReal.ofReal ((3 * Real.pi * ρ ^ 2 / 8) * Real.log A))⁻¹ *
        ∫⁻ v in ball (0:ℂ) (2 * ρ), boxRowMarkedDensity P i (poissonProbeLogAverage i (v+z)) z := by
  obtain ⟨μ,hμ,h⟩ := exists_boxRowMarkedMeasure P i z
  let f (X : BandMatrix W n) (v : ℂ) := poissonProbeLogAverage i (v+z) (z,X)
  have hf : Measurable (Function.uncurry f) :=
    measurable_poissonProbeLogAverage_comp i (measurable_snd.add_const z)
      ((measurable_const (a := z)).prodMk measurable_fst)
  have hm (v : ℂ) : Measurable (poissonProbeLogAverage i (v+z)) :=
    measurable_poissonProbeLogAverage_comp i measurable_const measurable_id
  have he (v : ℂ) : boxRowMarkedDensity P i (poissonProbeLogAverage i (v+z)) z =
      ∫⁻ X, f X v ∂μ := h _ (hm v)
  simp_rw [he]
  constructor
  · exact hf.lintegral_prod_left' (μ := μ)
  rw [h _ (measurable_poissonProbeLogCost i ρ A)]
  let ν := (volume : Measure ℂ).restrict (ball 0 (2 * ρ))
  let K := (ENNReal.ofReal ((3 * Real.pi * ρ ^ 2 / 8) * Real.log A))⁻¹
  change (∫⁻ X, K * ∫⁻ v, f X v ∂ν ∂μ) = K * ∫⁻ v, ∫⁻ X, f X v ∂μ ∂ν
  have hi : Measurable fun X ↦ ∫⁻ v, f X v ∂ν := hf.lintegral_prod_right' (ν := ν)
  rw [lintegral_const_mul K hi,
    lintegral_lintegral_swap hf.aemeasurable]

theorem poissonProbeLogCost_sum_le (P : BoxEntrySupport W n) [DecidablePred P]
    (ρ A : ℝ) (z : ℂ) (E : ℝ≥0∞)
    (h : ∀ u ∈ ball z (2 * ρ), ∑ i, boxRowMarkedDensity P i (poissonProbeLogAverage i u) z ≤ E) :
    (∑ i, boxRowMarkedDensity P i (poissonProbeLogCost i ρ A) z) ≤
      (ENNReal.ofReal ((3 * Real.pi * ρ ^ 2 / 8) * Real.log A))⁻¹ *
        (E * volume (ball (0:ℂ) (2 * ρ))) := by
  simp_rw [fun i ↦ (poissonProbeLog_disk_exchange P i ρ A z).2]
  rw [← Finset.mul_sum,← lintegral_finsetSum _ (fun i _ ↦
      (poissonProbeLog_disk_exchange P i ρ A z).1),← setLIntegral_const]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_ball ?_) _
  intro v hv
  exact h (v+z) (by simpa [mem_ball,dist_eq_norm] using hv)

end NHBandPoisson

