module

public import NHBandPoisson.ReciprocalMinimumGumbel

/-! The survival probability of a finite independent minimum is
the product of the individual strict upper probabilities. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def independentSampleMinimumSurvival (μ : Measure ℝ) (W : ℕ) (x : ℝ) : ℝ :=
  (Measure.pi (fun _ : Fin W ↦ μ)).real {y : Fin W → ℝ | ∀ i, x < y i}

theorem independentSampleMinimumSurvival_eq_pow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (W : ℕ) (x : ℝ) :
    independentSampleMinimumSurvival μ W x = (1-μ.real (Iic x))^W := by
  have he : {y : Fin W → ℝ | ∀ i, x < y i} = univ.pi (fun _ : Fin W ↦ Ioi x) := by
    ext y
    simp
  rw [independentSampleMinimumSurvival,he,measureReal_def,Measure.pi_pi,
    ENNReal.toReal_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change (μ.real (Ioi x))^W = _
  rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic]

end NHBandPoisson
