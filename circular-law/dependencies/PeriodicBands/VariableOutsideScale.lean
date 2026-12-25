module

public import PeriodicBands.VariableCrossEnergy
public import PeriodicBands.CoarseHilbertSchmidtScale

/-! # The off-diagonal H0 scale for unequal coarse blocks -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def variableOutsideScale {Ω : Type*} (v : ℕ → ℕ) (r M : ℕ)
    (off : Ω → VariableBlockOutsideData v r) (ω : Ω) : ℝ :=
  coarseHilbertSchmidtScale M (variableCrossEnergy v r (off ω))

theorem variableOutsideScale_measurable {Ω : Type*} [MeasurableSpace Ω]
    (v : ℕ → ℕ) (r M : ℕ) (off : Ω → VariableBlockOutsideData v r) (hOff : Measurable off) :
    Measurable (variableOutsideScale v r M off) :=
  (coarseHilbertSchmidtScale_measurable M).comp ((variableCrossEnergy_measurable v r).comp hOff)

theorem variableOutsideScale_ge_one {Ω : Type*} (v : ℕ → ℕ) (r M : ℕ)
    (off : Ω → VariableBlockOutsideData v r) (ω : Ω) : 1 ≤ variableOutsideScale v r M off ω :=
  coarseHilbertSchmidtScale_ge_one _ _

theorem variableOutsideScale_hilbert_schmidt_form {Ω : Type*} (v : ℕ → ℕ) (r M : ℕ)
    (off : Ω → VariableBlockOutsideData v r) (ω : Ω) :
    variableOutsideScale v r M off ω =
      1 + Real.sqrt (variableCrossEnergy v r (off ω)) / Real.sqrt (M : ℝ) := by
  simp only [variableOutsideScale, coarseHilbertSchmidtScale,
    Real.sqrt_div (variableCrossEnergy_nonneg v r (off ω))]

end PeriodicBands
