module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The absolute displacement of two real points is the integral
of their disagreement over threshold indicators. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def realThresholdIndicator (t y : ℝ) : ℝ := if t < y then 1 else 0

theorem measurable_realThresholdIndicator (t : ℝ) : Measurable (realThresholdIndicator t) := by
  unfold realThresholdIndicator
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem realThresholdIndicator_nonneg (t y : ℝ) : 0 ≤ realThresholdIndicator t y := by
  unfold realThresholdIndicator
  split_ifs <;> norm_num

theorem realThresholdIndicator_le_one (t y : ℝ) : realThresholdIndicator t y ≤ 1 := by
  unfold realThresholdIndicator
  split_ifs <;> norm_num

theorem realThresholdIndicator_mono (t : ℝ) : Monotone (realThresholdIndicator t) := by
  intro x y hxy
  by_cases h : t < x
  · simp [realThresholdIndicator,h,h.trans_le hxy]
  · simpa [realThresholdIndicator,h] using realThresholdIndicator_nonneg t y

private theorem realThresholdIndicator_eq_indicator (t : ℝ) :
    realThresholdIndicator t = (Ioi t).indicator (1:ℝ → ℝ) := rfl

theorem integrable_realThresholdIndicator (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (realThresholdIndicator t) μ := by
  rw [realThresholdIndicator_eq_indicator]
  exact (integrable_const (μ:=μ) (1:ℝ)).indicator measurableSet_Ioi

theorem integral_realThresholdIndicator (μ : Measure ℝ) (t : ℝ) :
    (∫ y, realThresholdIndicator t y ∂μ) = μ.real (Ioi t) := by
  rw [realThresholdIndicator_eq_indicator]
  exact integral_indicator_one measurableSet_Ioi

def realThresholdDisagreement (t : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |realThresholdIndicator t p.1-realThresholdIndicator t p.2|

theorem measurable_realThresholdDisagreement :
    Measurable (fun p : ℝ × (ℝ × ℝ) ↦ realThresholdDisagreement p.1 p.2) := by
  have h₁ : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ realThresholdIndicator p.1 p.2.1) :=
    Measurable.ite (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
      measurable_const measurable_const
  have h₂ : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ realThresholdIndicator p.1 p.2.2) :=
    Measurable.ite (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd))
      measurable_const measurable_const
  exact (continuous_abs.measurable.comp (h₁.sub h₂)).ennreal_ofReal

private theorem lintegral_realThresholdDisagreement_of_le {x y : ℝ} (h : x ≤ y) :
    (∫⁻ t, realThresholdDisagreement t (x,y)) = ENNReal.ofReal (y-x) := by
  have he (t : ℝ) : realThresholdDisagreement t (x,y) = (Ico x y).indicator 1 t := by
    unfold realThresholdDisagreement realThresholdIndicator
    dsimp only
    by_cases hx : t < x
    · have hy : t < y := hx.trans_le h
      have ht : t ∉ Ico x y := fun ht ↦ hx.not_ge ht.1
      simp [hx,hy,indicator_of_notMem ht]
    · by_cases hy : t < y
      · have ht : t ∈ Ico x y := ⟨le_of_not_gt hx,hy⟩
        rw [if_neg hx,if_pos hy,indicator_of_mem ht]
        norm_num
      · have ht : t ∉ Ico x y := fun ht ↦ hy ht.2
        simp [hx,hy,indicator_of_notMem ht]
  simp_rw [he]
  rw [lintegral_indicator_one measurableSet_Ico,Real.volume_Ico]

theorem lintegral_realThresholdDisagreement (p : ℝ × ℝ) :
    (∫⁻ t, realThresholdDisagreement t p) = ENNReal.ofReal |p.1-p.2| := by
  rcases p with ⟨x,y⟩
  rcases le_total x y with h | h
  · rw [lintegral_realThresholdDisagreement_of_le h]
    simp only [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h)]
  · have he (t : ℝ) : realThresholdDisagreement t (x,y) = realThresholdDisagreement t (y,x) := by
      unfold realThresholdDisagreement
      rw [abs_sub_comm]
    simp_rw [he]
    rw [lintegral_realThresholdDisagreement_of_le h]
    simp only [abs_of_nonneg (sub_nonneg.mpr h)]

theorem lintegral_abs_sub_eq_lintegral_realThresholdDisagreement (π : Measure (ℝ × ℝ)) [SFinite π] :
    (∫⁻ p, ENNReal.ofReal |p.1-p.2| ∂π) = ∫⁻ t, (∫⁻ p, realThresholdDisagreement t p ∂π) := by
  simp_rw [← lintegral_realThresholdDisagreement]
  exact (lintegral_lintegral_swap measurable_realThresholdDisagreement.aemeasurable).symm

end NHBandPoisson
