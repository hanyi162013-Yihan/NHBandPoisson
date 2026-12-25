module

public import NHBandPoisson.CrossoverConeAllStartRadialIdentification
public import NHBandPoisson.CrossoverConeActualChamberSemigroup

/-! Positive-time analytic chamber rows compose from arbitrary
confluent initial spectra, with a strict spectrum at each positive time. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

theorem crossoverFreeWeylStrictChamberKernel_eq_analytic {T : ℝ} (hT : 0<T) (k : ℕ) :
    crossoverFreeWeylStrictChamberKernel k T = crossoverConeWeylChamberKernel (k+1) T := by
  ext x : 1
  rw [crossoverFreeWeylStrictChamberKernel_apply,crossoverFreeWeylConeChamberKernel_diagonal_eq_heat hT k]

theorem crossoverConeWeylChamberKernel_comp_confluent {S T : ℝ} (hS : 0<S) (hT : 0<T)
    (k : ℕ) :
    crossoverConeWeylChamberKernel (k+1) T ∘ₖ crossoverConeWeylChamberConfluentKernel k S =
      crossoverConeWeylChamberConfluentKernel k (S+T) := by
  ext x : 1
  have h := congrArg
    (fun K : Kernel (CrossoverPositiveCone (k+1)) (CrossoverWeylChamber (k+1)) ↦
      K (crossoverConeDiagonalState x))
    (crossoverFreeWeylConeChamberKernel_comp_strictChamber hS hT k)
  rw [Kernel.comp_apply,crossoverConeWeylChamberConfluentKernel_apply,
    crossoverConeWeylChamberConfluentKernel_apply,← crossoverFreeWeylStrictChamberKernel_eq_analytic hT k]
  exact h

end NHBandPoisson
