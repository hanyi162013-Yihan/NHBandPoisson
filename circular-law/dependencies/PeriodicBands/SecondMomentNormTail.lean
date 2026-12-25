module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # A norm tail is bounded by its literal second moment -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem norm_tail_second_moment {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → E)
    (hX : Integrable (fun x => ‖X x‖ ^ 2) μ) {v : ℝ} (hv : 0 < v) :
    μ.real {x | v ≤ ‖X x‖} ≤ (∫ x, ‖X x‖ ^ 2 ∂μ) / v ^ 2 := by
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun x => sq_nonneg ‖X x‖)) hX (v ^ 2)
  have hSub : {x | v ≤ ‖X x‖} ⊆ {x | v ^ 2 ≤ ‖X x‖ ^ 2} := by
    intro x hx
    exact pow_le_pow_left₀ hv.le hx 2
  have hMono := measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hSub
  apply (le_div_iff₀ (sq_pos_of_pos hv)).mpr
  exact (mul_le_mul_of_nonneg_right hMono (sq_nonneg v)).trans (by simpa only [mul_comm] using hMark)

end PeriodicBands
