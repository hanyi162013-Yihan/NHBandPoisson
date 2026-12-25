module

public import PeriodicBands.VariableOutsideMatrix
public import PeriodicBands.VariableOutsideScale
public import PeriodicBands.OriginalShiftedEnergy

/-! # Original outside entries and exact dimension for unequal blocks -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def variableBlockIndexEquivFin (v : ℕ → ℕ) (r M : ℕ) (hDim : variableBlockDimension v r = M) :
    VariableBlockIndex v r ≃ Fin M :=
  (Fintype.equivFin _).trans (finCongr ((variableBlockIndex_card v r).trans hDim))

def originalVariableOutside (v : ℕ → ℕ) (r M : ℕ) (hDim : variableBlockDimension v r = M)
    (η : Fin M → Fin M → ℝ) (D : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → Fin M → ℝ) :
    VariableBlockOutsideData v r :=
  variableOutsideDataOfMatrix v r ((originalRectangularNoise η x + D).submatrix
    (variableBlockIndexEquivFin v r M hDim) (variableBlockIndexEquivFin v r M hDim))

theorem originalVariableOutside_measurable (v : ℕ → ℕ) (r M : ℕ) (hDim : variableBlockDimension v r = M)
    (η : Fin M → Fin M → ℝ) (D : Matrix (Fin M) (Fin M) ℂ) :
    Measurable (originalVariableOutside v r M hDim η D) := by
  have hNoise : Continuous (fun x => originalRectangularNoise η x + D) := by
    unfold originalRectangularNoise
    fun_prop
  exact (variableOutsideDataOfMatrix_measurable v r).comp
    ((matrix_submatrix_measurable _ _).comp hNoise.measurable)

theorem originalVariableOutside_energy (v : ℕ → ℕ) (r M : ℕ) (hDim : variableBlockDimension v r = M)
    (η : Fin M → Fin M → ℝ) (D : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → Fin M → ℝ) :
    variableOutsideEnergy v r (originalVariableOutside v r M hDim η D x) =
      ∑ i, ∑ j, ‖(originalRectangularNoise η x + D) i j‖ ^ 2 := by
  rw [originalVariableOutside, variableOutsideDataOfMatrix_energy]
  simpa only [Matrix.submatrix_apply] using matrix_entry_energy_equiv
    (variableBlockIndexEquivFin v r M hDim) (originalRectangularNoise η x + D)

theorem original_variable_outside_energy_integrable (v : ℕ → ℕ) (r M : ℕ)
    (hDim : variableBlockDimension v r = M) (laws : Fin M → Fin M → RealEntryLaw)
    (η : Fin M → Fin M → ℝ) (D : Matrix (Fin M) (Fin M) ℂ) :
    Integrable (fun x => variableOutsideEnergy v r (originalVariableOutside v r M hDim η D x))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  simp only [originalVariableOutside_energy]
  exact original_shifted_energy_integrable laws η D

theorem original_variable_outside_energy_expectation (v : ℕ → ℕ) (r M : ℕ)
    (hDim : variableBlockDimension v r = M) (laws : Fin M → Fin M → RealEntryLaw)
    (η : Fin M → Fin M → ℝ) (D : Matrix (Fin M) (Fin M) ℂ) {B C : ℝ}
    (hVariance : (∑ i, ∑ j, η i j ^ 2 / M) ≤ B * M) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, variableOutsideEnergy v r (originalVariableOutside v r M hDim η D x)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤ 2 * (B + C ^ 2) * M := by
  simp only [originalVariableOutside_energy]
  apply (original_shifted_energy_expectation_of_total_variance laws η D hVariance hC hD).trans_eq
  ring

theorem original_variable_cross_energy_integrable (v : ℕ → ℕ) (r M : ℕ)
    (hDim : variableBlockDimension v r = M) (laws : Fin M → Fin M → RealEntryLaw)
    (η : Fin M → Fin M → ℝ) (D : Matrix (Fin M) (Fin M) ℂ) :
    Integrable (fun x => variableCrossEnergy v r (originalVariableOutside v r M hDim η D x))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  have hInt := original_variable_outside_energy_integrable v r M hDim laws η D
  have hMeas := (variableCrossEnergy_measurable v r).comp (originalVariableOutside_measurable v r M hDim η D)
  apply hInt.mono' hMeas.aestronglyMeasurable
  apply ae_of_all
  intro x
  simp only [Function.comp_def]
  rw [Real.norm_eq_abs, abs_of_nonneg (variableCrossEnergy_nonneg v r _)]
  exact variableCrossEnergy_le_full v r _

theorem original_variable_outside_scale_second_moment (v : ℕ → ℕ) (r M : ℕ)
    (hM : 0 < M) (hDim : variableBlockDimension v r = M) (laws : Fin M → Fin M → RealEntryLaw)
    (η : Fin M → Fin M → ℝ) (D : Matrix (Fin M) (Fin M) ℂ) {B C : ℝ}
    (hVariance : (∑ i, ∑ j, η i j ^ 2 / M) ≤ B * M) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, variableOutsideScale v r M (originalVariableOutside v r M hDim η D) x ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤ 2 + 4 * (B + C ^ 2) := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let E := fun x : Fin M → Fin M → ℝ => variableCrossEnergy v r (originalVariableOutside v r M hDim η D x)
  have hMeas : Measurable E := (variableCrossEnergy_measurable v r).comp (originalVariableOutside_measurable v r M hDim η D)
  have hInt : Integrable E μ := original_variable_cross_energy_integrable v r M hDim laws η D
  have hMean : (∫ x, E x ∂μ) ≤ (2 * (B + C ^ 2)) * M := by
    apply (integral_mono hInt (original_variable_outside_energy_integrable v r M hDim laws η D)
      (fun x => variableCrossEnergy_le_full v r _)).trans
    exact original_variable_outside_energy_expectation v r M hDim laws η D hVariance hC hD
  have h := coarse_scale_square_expectation μ hM E hMeas hInt (fun x => variableCrossEnergy_nonneg v r _) hMean
  apply h.trans_eq
  ring

theorem original_variable_scale_second_moment_full_law {F : Type*} (laws : F → RealEntryLaw)
    (v : ℕ → ℕ) (r M : ℕ) (hM : 0 < M) (hDim : variableBlockDimension v r = M)
    (tags : (k : ℕ) → Fin (v k) → Fin (v k) → F)
    (outsideLaws : Fin M → Fin M → RealEntryLaw) (η : Fin M → Fin M → ℝ)
    (D : Matrix (Fin M) (Fin M) ℂ) {B C : ℝ}
    (hVariance : (∑ i, ∑ j, η i j ^ 2 / M) ≤ B * M) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ z, variableOutsideScale v r M (originalVariableOutside v r M hDim η D) (variableOutside v r z) ^ 2
      ∂originalVariableBlockLaw
        (Measure.pi (fun i => Measure.pi (fun j => (outsideLaws i j).law))) laws v tags r) ≤
      2 + 4 * (B + C ^ 2) := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (outsideLaws i j).law))
  have hMeas : Measurable (fun x => variableOutsideScale v r M (originalVariableOutside v r M hDim η D) x ^ 2) :=
    (variableOutsideScale_measurable v r M _ (originalVariableOutside_measurable v r M hDim η D)).pow_const 2
  have hEq := EllipticLaw.integral_comp_measurePreserving (variableOutside_measurePreserving μ laws v tags r)
    (g := fun x => variableOutsideScale v r M (originalVariableOutside v r M hDim η D) x ^ 2)
      hMeas.aestronglyMeasurable
  apply hEq.trans_le
  exact original_variable_outside_scale_second_moment v r M hM hDim outsideLaws η D hVariance hC hD

end PeriodicBands
