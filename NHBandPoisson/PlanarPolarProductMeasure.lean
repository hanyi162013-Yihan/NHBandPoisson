module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Planar area in polar coordinates has radius weight and unrestricted
Lebesgue angle on the open interval between the two cuts. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def polarRadiusMeasure : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioi 0)).withDensity ENNReal.ofReal

def polarAngleMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)

instance : SigmaFinite polarRadiusMeasure := by
  unfold polarRadiusMeasure
  exact SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)

instance : IsFiniteMeasure polarAngleMeasure := by
  unfold polarAngleMeasure
  infer_instance

theorem measurable_complexPolarSymm : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
  have h : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p ↦ p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I) := funext Complex.polarCoord_symm_apply
  rw [h]
  fun_prop

theorem measurePreserving_complexPolarSymm :
    MeasurePreserving (Complex.polarCoord.symm : ℝ × ℝ → ℂ)
      (polarRadiusMeasure.prod polarAngleMeasure) volume := by
  refine ⟨measurable_complexPolarSymm, ?_⟩
  unfold polarRadiusMeasure polarAngleMeasure
  rw [prod_withDensity_left ENNReal.measurable_ofReal, Measure.prod_restrict,
    ← Measure.volume_eq_prod, ← Complex.polarCoord_target]
  apply Measure.ext_of_lintegral
  intro f hf
  have hWeight : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal z.1) := ENNReal.measurable_ofReal.comp measurable_fst
  have hF : Measurable (fun z : ℝ × ℝ ↦ f (Complex.polarCoord.symm z)) := hf.comp measurable_complexPolarSymm
  rw [lintegral_map hf measurable_complexPolarSymm, lintegral_withDensity_eq_lintegral_mul _ hWeight hF]
  exact Complex.lintegral_comp_polarCoord_symm f

theorem measurePreserving_complexPolarPairSymm :
    MeasurePreserving (Prod.map (Complex.polarCoord.symm : ℝ × ℝ → ℂ) Complex.polarCoord.symm)
      ((polarRadiusMeasure.prod polarAngleMeasure).prod (polarRadiusMeasure.prod polarAngleMeasure))
      (volume : Measure (ℂ × ℂ)) := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_complexPolarSymm.prod measurePreserving_complexPolarSymm

end NHBandPoisson
