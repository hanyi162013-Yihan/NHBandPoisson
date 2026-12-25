module

public import Mathlib.MeasureTheory.Integral.Layercake

/-! An integrable upper bound on the positive tail implies
integrability of the nonnegative observable. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson

theorem integrable_of_nonnegative_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hNonneg : 0 ≤ᵐ[μ] Y) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hTail : ∀ t > 0, μ.real {p | t < Y p} ≤ g t) :
    Integrable Y μ := by
  refine ⟨hY.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt μ hNonneg hY]
  apply lt_of_le_of_lt (lintegral_mono_ae ?_) hg.lintegral_lt_top
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {p | t < Y p})]
  exact ENNReal.ofReal_le_ofReal (hTail t ht)

end NHBandPoisson
