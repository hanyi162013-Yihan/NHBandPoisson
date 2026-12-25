module

public import NHBandPoisson.PoissonProbeSlope

/-! Section 7.2, Step 4. A measurable disk integral bounds the probability
of a large derivative on the smaller disk, without a measurability assumption
on the exceptional set. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix Classical

namespace NHBandPoisson

set_option maxHeartbeats 400000

variable {W n : ℕ}

def poissonProbeLogAverage (i : Site W n) (u : ℂ) (q : ℂ × BandMatrix W n) : ℝ≥0∞ :=
  ∫⁻ b, ENNReal.ofReal (poissonProbeLog (poissonProbeSlope i q.2 b u)) ∂poissonProbeRowLaw i

theorem measurable_poissonProbeLogAverage (i : Site W n) :
    Measurable (fun p : ℂ × (ℂ × BandMatrix W n) ↦ poissonProbeLogAverage i p.1 p.2) := by
  have hm : Measurable fun p : (ℂ × (ℂ × BandMatrix W n)) × (OpenRowColumns i → ℂ) ↦
      ENNReal.ofReal (poissonProbeLog (poissonProbeSlope i p.1.2.2 p.2 p.1.1)) :=
    (continuous_poissonProbeLog.measurable.comp ((measurable_poissonProbeSlope i).comp
      (((measurable_fst.snd.snd).prodMk measurable_snd).prodMk measurable_fst.fst))).ennreal_ofReal
  exact hm.lintegral_prod_right' (ν := poissonProbeRowLaw i)

theorem measurable_poissonProbeLogAverage_comp {X : Type*} [MeasurableSpace X]
    (i : Site W n) {u : X → ℂ} {q : X → ℂ × BandMatrix W n}
    (hu : Measurable u) (hq : Measurable q) :
    Measurable (fun x ↦ poissonProbeLogAverage i (u x) (q x)) := by
  simpa only [Function.comp_def] using
    (measurable_poissonProbeLogAverage i).comp (hu.prodMk hq)

def poissonProbeLogCost (i : Site W n) (ρ A : ℝ) (q : ℂ × BandMatrix W n) : ℝ≥0∞ :=
  (ENNReal.ofReal ((3 * Real.pi * ρ ^ 2 / 8) * Real.log A))⁻¹ *
    ∫⁻ v in ball (0:ℂ) (2 * ρ), poissonProbeLogAverage i (v + q.1) q

theorem measurable_poissonProbeLogCost (i : Site W n) (ρ A : ℝ) :
    Measurable (poissonProbeLogCost i ρ A) := by
  have hm : Measurable fun p : (ℂ × BandMatrix W n) × ℂ ↦
      poissonProbeLogAverage i (p.2 + p.1.1) p.1 :=
    measurable_poissonProbeLogAverage_comp i (measurable_snd.add measurable_fst.fst) measurable_fst
  exact (hm.lintegral_prod_right' (ν := volume.restrict (ball (0:ℂ) (2 * ρ)))).const_mul _

theorem poissonProbeSupEvent_le_logCost (hW : 0 < W) (i : Site W n)
    {ρ A : ℝ} (hρ : 0 < ρ) (hA : 1 < A) (q : ℂ × BandMatrix W n) :
    poissonProbeRowLaw i (poissonProbeSupEvent i ρ A q) ≤ poissonProbeLogCost i ρ A q := by
  let μ := poissonProbeRowLaw i
  let ν := (volume : Measure ℂ).restrict (ball q.1 (2 * ρ))
  let T := ENNReal.ofReal ((3 * Real.pi * ρ ^ 2 / 8) * Real.log A)
  let f (b : OpenRowColumns i → ℂ) (u : ℂ) :=
    ENNReal.ofReal (poissonProbeLog (poissonProbeSlope i q.2 b u))
  have hT : T ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by have := Real.log_pos hA; positivity)
  have hm : Measurable (Function.uncurry f) :=
    (continuous_poissonProbeLog.measurable.comp ((measurable_poissonProbeSlope i).comp
      (((measurable_const (a := q.2)).prodMk measurable_fst).prodMk measurable_snd))).ennreal_ofReal
  have hg : Measurable fun u ↦ poissonProbeLogAverage i u q :=
    measurable_poissonProbeLogAverage_comp i measurable_id measurable_const
  have hsub : poissonProbeSupEvent i ρ A q ⊆ {b | T ≤ ∫⁻ u, f b u ∂ν} :=
    fun _ hb ↦ poissonProbeSupEvent_disk_le hW i hρ (zero_lt_one.trans hA) q hb
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (μ := μ)
    (hm.lintegral_prod_right' (ν := ν)).aemeasurable hT ENNReal.ofReal_ne_top).trans_eq ?_)
  change (∫⁻ b, ∫⁻ u, f b u ∂ν ∂μ) / T = _
  rw [lintegral_lintegral_swap hm.aemeasurable,div_eq_mul_inv,mul_comm,poissonProbeLogCost,
    lintegral_add_center_ball hg]
  rfl

end NHBandPoisson

