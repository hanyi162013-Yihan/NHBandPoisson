module

public import PeriodicBands.VariableOutsideEnergy

/-! # The energy of off-diagonal coarse blocks, including their means

Diagonal deformations are omitted from this energy. It is the quantity
that enters the H0 factor in C.10; the full energy is used for norm caps.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def variableCrossEnergy (v : ℕ → ℕ) : (r : ℕ) → VariableBlockOutsideData v r → ℝ
  | 0, _ => 0
  | r + 1, x => variableCrossEnergy v r x.1 +
      (∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2) + (∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2)

theorem variableCrossEnergy_nonneg (v : ℕ → ℕ) (r : ℕ) (x : VariableBlockOutsideData v r) :
    0 ≤ variableCrossEnergy v r x := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      dsimp only [variableCrossEnergy]
      exact add_nonneg (add_nonneg (ih x.1) (by positivity)) (by positivity)

theorem variableCrossEnergy_measurable (v : ℕ → ℕ) (r : ℕ) : Measurable (variableCrossEnergy v r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      have hPrev : Measurable (fun x : VariableBlockOutsideData v (r + 1) => variableCrossEnergy v r x.1) :=
        ih.comp measurable_fst
      change Measurable (fun x : VariableBlockOutsideData v (r + 1) => variableCrossEnergy v r x.1 +
        (∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2) + (∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2))
      fun_prop

theorem variableCrossEnergy_le_full (v : ℕ → ℕ) (r : ℕ) (x : VariableBlockOutsideData v r) :
    variableCrossEnergy v r x ≤ variableOutsideEnergy v r x := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      have h := ih x.1
      have hD : 0 ≤ ∑ i, ∑ j, ‖x.2.2.2 i j‖ ^ 2 := by positivity
      dsimp only [variableCrossEnergy, variableOutsideEnergy]
      linarith

theorem variableCrossEnergy_components (v : ℕ → ℕ) (r : ℕ) (x : VariableBlockOutsideData v (r + 1)) :
    variableCrossEnergy v r x.1 ≤ variableCrossEnergy v (r + 1) x ∧
      (∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2) ≤ variableCrossEnergy v (r + 1) x ∧
      (∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2) ≤ variableCrossEnergy v (r + 1) x := by
  have hPrev := variableCrossEnergy_nonneg v r x.1
  have hB : 0 ≤ ∑ i, ∑ j, ‖x.2.1 i j‖ ^ 2 := by positivity
  have hC : 0 ≤ ∑ i, ∑ j, ‖x.2.2.1 i j‖ ^ 2 := by positivity
  dsimp only [variableCrossEnergy]
  exact ⟨by linarith, by linarith, by linarith⟩

end PeriodicBands
