module

public import PeriodicBands.RademacherExample
public import PeriodicBands.FairProductSmallBall

/-! # Exposing an exact Rademacher sample through an independent fair bit -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def fairBitSign (b : Bool) : ℝ := if b then 1 else -1

theorem fair_bit_sign_measurePreserving :
    MeasurePreserving fairBitSign (bernoulliMeasure true false fairChoiceParameter) rademacherLaw := by
  refine ⟨measurable_of_finite _, ?_⟩
  rw [map_bernoulliMeasure' true false (measurable_of_finite _) fairChoiceParameter]
  change bernoulliMeasure (1 : ℝ) (-1) fairChoiceParameter = rademacherLaw
  ext s hs
  simp only [bernoulliMeasure, rademacherLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hc : (unitInterval.toNNReal fairChoiceParameter : ENNReal) = 1 / 2 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [fairChoiceParameter, unitInterval.coe_toNNReal]
  have hc' : (unitInterval.toNNReal (unitInterval.symm fairChoiceParameter) : ENNReal) = 1 / 2 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [fairChoiceParameter, unitInterval.coe_toNNReal]
  change (unitInterval.toNNReal fairChoiceParameter : ENNReal) * (Measure.dirac (1 : ℝ)) s +
      (unitInterval.toNNReal (unitInterval.symm fairChoiceParameter) : ENNReal) * (Measure.dirac (-1 : ℝ)) s = _
  rw [hc, hc']

theorem fair_sign_vector_measurePreserving {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun ε : ι → Bool => fun i => fairBitSign (ε i))
      (EllipticLaw.subsetSamplingMeasure fairChoiceParameter) (Measure.pi (fun _ : ι => rademacherLaw)) :=
  measurePreserving_pi _ _ (fun _ => fair_bit_sign_measurePreserving)

theorem rademacher_law_abs_le_one : ∀ᵐ x ∂rademacherLaw, |x| ≤ 1 := by
  simp [ae_iff, rademacherLaw, Measure.add_apply, Measure.smul_apply]

end PeriodicBands
