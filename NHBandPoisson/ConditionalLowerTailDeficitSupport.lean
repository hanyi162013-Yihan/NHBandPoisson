module

public import NHBandPoisson.ConditionalLowerTailDeficitLaw

/-! A positive cutoff of a nonnegative law gives a nonnegative
deficit with an explicit finite support bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem ae_mem_Icc_lowerTailDeficitLaw (μ : ProbabilityMeasure ℝ)
    (hμ : ∀ᵐ y ∂(μ : Measure ℝ), 0 ≤ y) {x : ℝ} (hx : 0 < x)
    (hPos : 0 < (μ : Measure ℝ).real (Iic x)) :
    ∀ᵐ y ∂(lowerTailDeficitLaw μ x : Measure ℝ), y ∈ Icc 0 x⁻¹ := by
  let P := (μ : Measure ℝ)
  have hNZ : P (Iic x) ≠ 0 := by
    intro he
    have h : P.real (Iic x) = 0 := by rw [measureReal_def,he,ENNReal.toReal_zero]
    exact hPos.ne' h
  unfold lowerTailDeficitLaw
  rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hNZ]
  refine (ae_map_iff (measurable_lowerTailDeficit x).aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [ae_cond_mem (μ:=P) (s:=Iic x) measurableSet_Iic,
    (cond_absolutelyContinuous (μ:=P) (s:=Iic x)).ae_le hμ] with y hy hy₀
  have hX : 0 < x^2 := sq_pos_of_pos hx
  refine ⟨div_nonneg (sub_nonneg.mpr hy) hX.le,(div_le_iff₀ hX).mpr ?_⟩
  rw [pow_two,← mul_assoc,inv_mul_cancel₀ hx.ne',one_mul]
  exact sub_le_self _ hy₀

theorem integrable_pow_lowerTailDeficitLaw (μ : ProbabilityMeasure ℝ)
    (hμ : ∀ᵐ y ∂(μ : Measure ℝ), 0 ≤ y) {x : ℝ} (hx : 0 < x)
    (hPos : 0 < (μ : Measure ℝ).real (Iic x)) (k : ℕ) :
    Integrable (fun y : ℝ ↦ y^k) (lowerTailDeficitLaw μ x : Measure ℝ) := by
  have hM : Measurable (fun y : ℝ ↦ y^k) := (continuous_id.pow k).measurable
  apply Integrable.of_bound hM.aestronglyMeasurable ((x⁻¹)^k)
  filter_upwards [ae_mem_Icc_lowerTailDeficitLaw μ hμ hx hPos] with y hy
  rw [Real.norm_of_nonneg (pow_nonneg hy.1 _)]
  exact pow_le_pow_left₀ hy.1 hy.2 _

end NHBandPoisson
