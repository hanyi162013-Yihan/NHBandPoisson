module

public import NHBandPoisson.GaussianRowFrameHaarLaw
public import NHBandPoisson.RingVarianceProfile

/-! Real scaling of a circular Gaussian row array multiplies its entry
variance by the square of the scale. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix NNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

theorem measurePreserving_smul_circularGaussianRowArray (σ : ℝ≥0) (s : ℝ) :
    MeasurePreserving (fun z : Matrix I J ℂ ↦ (s : ℂ) • z)
      (circularGaussianRowArrayLaw I J σ)
      (circularGaussianRowArrayLaw I J (⟨s ^ 2, sq_nonneg s⟩ * σ)) := by
  have hS : MeasurePreserving (fun z : ℂ ↦ (s : ℂ) * z) (circularGaussian σ)
      (circularGaussian (⟨s ^ 2, sq_nonneg s⟩ * σ)) :=
    ⟨(continuous_const.mul continuous_id).measurable, circularGaussian_map_real_mul σ s⟩
  have hRow : MeasurePreserving (fun z : J → ℂ ↦ fun k ↦ (s : ℂ) * z k)
      (Measure.pi (fun _ : J ↦ circularGaussian σ))
      (Measure.pi (fun _ : J ↦ circularGaussian (⟨s ^ 2, sq_nonneg s⟩ * σ))) :=
    measurePreserving_pi _ _ fun _ ↦ hS
  exact measurePreserving_pi _ _ fun _ ↦ hRow

end NHBandPoisson
