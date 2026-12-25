module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Real

/-! Event-wise total variation controls expectations of measurable
tests with values in the unit interval. -/

@[expose] public section

open MeasureTheory Set Filter

namespace NHBandPoisson

theorem abs_integral_sub_le_of_probabilityVariation {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (hVar : ∀ S : Set Ω,MeasurableSet S → |μ.real S-ν.real S|≤ε)
    {f : Ω→ℝ} (hf : Measurable f) (hBounds : ∀ x,f x∈Icc (0:ℝ) 1) :
    |(∫ x,f x ∂μ)-(∫ x,f x ∂ν)|≤ε := by
  have hInt (P : Measure Ω) [IsProbabilityMeasure P] : Integrable f P :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hBounds x).1]; exact (hBounds x).2)
  let tail (P : Measure Ω) (t : ℝ) := P.real {x | t≤f x}
  let ρ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hTailI (P : Measure Ω) [IsProbabilityMeasure P] : Integrable (tail P) ρ := by
    have hM : Measurable (tail P) := Antitone.measurable fun a b hab ↦
      measureReal_mono (fun x hx ↦ hab.trans hx) (measure_ne_top P _)
    apply Integrable.of_bound hM.aestronglyMeasurable 1
    apply ae_of_all
    intro t
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (μ:=P) (subset_univ _) (measure_ne_top P _)).trans_eq (by simp)
  have hLayer (P : Measure Ω) [IsProbabilityMeasure P] : (∫ x,f x ∂P)=∫ t,tail P t ∂ρ :=
    (hInt P).integral_eq_integral_Ioc_meas_le
      (ae_of_all _ fun x ↦ (hBounds x).1) (ae_of_all _ fun x ↦ (hBounds x).2)
  rw [hLayer μ,hLayer ν,← integral_sub (hTailI μ) (hTailI ν),← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ:=ρ) (f:=fun t ↦ tail μ t-tail ν t)
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs]
      exact hVar _ (measurableSet_le measurable_const hf))
  have hρ : ρ.real univ=1 := by
    change ((volume : Measure ℝ).restrict (Ioc 0 1) univ).toReal=1
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal zero_le_one]
  rwa [hρ,mul_one] at h

end NHBandPoisson
