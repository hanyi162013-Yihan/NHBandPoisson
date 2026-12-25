module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi

/-! The two real radial coordinates used by the scalar determinant
have the same law after their width rescaling. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem crossoverExpMeasure_Iic {W : ℝ} (hW : 0<W) (t : ℝ) :
    expMeasure W (Iic t) =
      ENNReal.ofReal (if 0≤t then 1-Real.exp (-(W*t)) else 0) := by
  change (volume.withDensity (exponentialPDF W)) (Iic t) = _
  rw [withDensity_apply _ measurableSet_Iic,lintegral_exponentialPDF_eq_antiDeriv hW]

theorem measurePreserving_crossoverUnitExpScale {W : ℝ} (hW : 0<W) :
    MeasurePreserving (fun z : ℝ ↦ z/W) (expMeasure 1) (expMeasure W) := by
  have h : Measurable (fun z : ℝ ↦ z/W) := measurable_id.div_const _
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let : IsProbabilityMeasure ((expMeasure 1).map (fun z : ℝ ↦ z/W)) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance
  refine ⟨h,Measure.ext_of_Iic _ _ fun t ↦ ?_⟩
  rw [Measure.map_apply h measurableSet_Iic]
  have he : (fun z : ℝ ↦ z/W) ⁻¹' Iic t=Iic (W*t) := by
    ext z
    simp only [Set.mem_preimage,mem_Iic,div_le_iff₀ hW,mul_comm t W]
  rw [he,crossoverExpMeasure_Iic zero_lt_one,crossoverExpMeasure_Iic hW]
  simp only [mul_nonneg_iff_of_pos_left hW,one_mul]

theorem measurePreserving_crossoverUnitExpScale_pi {I : Type*} [Fintype I]
    {W : ℝ} (hW : 0<W) :
    MeasurePreserving (fun z : I → ℝ ↦ fun i ↦ z i/W)
      (Measure.pi (fun _ : I ↦ expMeasure 1)) (Measure.pi (fun _ : I ↦ expMeasure W)) := by
  let (i : I) : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let (i : I) : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure hW
  exact measurePreserving_pi (fun _ : I ↦ expMeasure 1) (fun _ : I ↦ expMeasure W)
    (fun _ ↦ measurePreserving_crossoverUnitExpScale hW)

end NHBandPoisson
