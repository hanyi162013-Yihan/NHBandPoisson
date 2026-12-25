module

public import PeriodicBands.ScalarBoundaryRowLinear
public import PeriodicBands.ComplexNoisePolynomialCutoff

/-! # Every original recurrence row, including its deterministic spectral shift, is a complex linear map of the augmented raw coordinate vector -/

@[expose] public section
noncomputable section
open Matrix
open EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def scalarComplexAugmentedRowMap {w n : ℕ} (θ : Fin n → Fin (2 * w + 1) → ℂ)
    (z : ℂ) (t : Fin n) :
    (Option (Fin (2 * w + 1)) → ℂ) →ₗ[ℂ] (Fin (2 * w) ⊕ Fin n → ℂ) :=
  LinearMap.pi (fun j =>
    (if h : t.val ≤ (scalarLiftedColumn w n j).val ∧ (scalarLiftedColumn w n j).val ≤ t.val + 2 * w then
      (θ t ⟨(scalarLiftedColumn w n j).val - t.val, by omega⟩ / Real.sqrt (2 * w + 1 : ℕ)) •
        (LinearMap.proj (some ⟨(scalarLiftedColumn w n j).val - t.val, by omega⟩) :
          (Option (Fin (2 * w + 1)) → ℂ) →ₗ[ℂ] ℂ)
    else 0) -
    if (scalarLiftedColumn w n j).val = t.val + w then z • LinearMap.proj none else 0)

theorem scalar_complex_augmented_row_apply {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (t : Fin n)
    (x : Fin n → Fin (2 * w + 1) → ℂ) (j : Fin (2 * w) ⊕ Fin n) :
    scalarComplexAugmentedRowMap θ z t
      (fun k => Option.elim k (1 : ℂ) (fun k => x t k)) j =
      scalarFiniteRecurrenceMatrix (complexRectangularNoise θ x) z t (scalarLiftedColumn w n j) := by
  unfold scalarComplexAugmentedRowMap scalarFiniteRecurrenceMatrix scalarFiniteWindowCoefficient complexRectangularNoise
  simp only [LinearMap.pi_apply, LinearMap.sub_apply]
  split_ifs <;> simp [LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, Complex.ofReal_mul] <;> ring

end PeriodicBands
