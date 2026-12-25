module

public import NHBandPoisson.CrossoverSourceCompactLinearContraction

/-! Mean estimates and finite sums of trace comparisons can be used on
the same varying-dimensional product probability spaces. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]

theorem tendsto_measureReal_norm_of_tendsto_integral_norm
    {E : Type*} [NormedAddCommGroup E] (μ : ∀ n,Measure (Ω n))
    [∀ n,IsFiniteMeasure (μ n)] (F : ∀ n,Ω n→E)
    (hI : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖F n x‖) (μ n))
    (hL : Tendsto (fun n ↦ ∫ x,‖F n x‖ ∂μ n) atTop (𝓝 0)) :
    ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x | ε<‖F n x‖}) atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa only [zero_div] using hL.div_const ε)
  filter_upwards [hI] with n hn
  apply (le_div_iff₀ hε).mpr
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ norm_nonneg (F n x)) hn ε
  rw [mul_comm] at h
  exact (mul_le_mul_of_nonneg_right (measureReal_mono (fun _ hx ↦ (show ε<‖F n _‖ from hx).le)
    (measure_ne_top _ _)) hε.le).trans h

theorem tendsto_measureReal_norm_add_sub_of_components
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsFiniteMeasure (μ n)]
    (F G : ∀ n,Ω n→ℂ) (f g : ℂ)
    (hF : ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x | ε<‖F n x-f‖}) atTop (𝓝 0))
    (hG : ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x | ε<‖G n x-g‖}) atTop (𝓝 0)) :
    ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x | ε<‖F n x+G n x-(f+g)‖}) atTop (𝓝 0) := by
  intro ε hε
  have h := tendsto_measureReal_norm_crossoverSource_linearCombination_gt μ
    (fun n x ↦ F n x-f) (fun n x ↦ G n x-g) (fun _ ↦ 1) (fun _ ↦ 1)
    (C:=1) zero_le_one (.of_forall fun _ ↦ by simp) hF hG ε hε
  simpa only [one_mul,show ∀ (u v : ℂ),u-f+(v-g)=u+v-(f+g) by intros; ring] using h

theorem tendsto_measureReal_norm_sub_of_components
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsFiniteMeasure (μ n)]
    (F G : ∀ n,Ω n→ℂ) (f g : ℂ)
    (hF : ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x | ε<‖F n x-f‖}) atTop (𝓝 0))
    (hG : ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x | ε<‖G n x-g‖}) atTop (𝓝 0)) :
    ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x | ε<‖F n x-G n x-(f-g)‖}) atTop (𝓝 0) := by
  have hG' : ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x | ε<‖-G n x-(-g)‖}) atTop (𝓝 0) := by
    simpa only [neg_sub_neg,norm_sub_rev] using hG
  simpa only [sub_eq_add_neg] using
    tendsto_measureReal_norm_add_sub_of_components μ F (fun n x ↦ -G n x) f (-g) hF hG'

end NHBandPoisson
