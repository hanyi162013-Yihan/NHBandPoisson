module

public import PeriodicBands.ScalarComplexAugmentedRow
public import PeriodicBands.ScalarWordMinorPolynomial
public import PeriodicBands.AlternatingSumRestriction

/-! # Actual cleared-word minor polynomials are multilinear forms of the augmented original physical row groups -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def complexScalarWordMinorMultilinearForm {w n m r : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) :
    MultilinearMap ℂ (fun _ : Fin n => Option (Fin (2 * w + 1)) → ℂ) ℂ :=
  let C := ((scalarSplitBoundary (n := n) (coordinateExteriorFrame I).transpose
    (coordinateExteriorFrame J).transpose).submatrix e id)
  (alternatingSumRight
    (Matrix.detRowAlternating : ((Fin (2 * w) ⊕ Fin n) → ℂ) [⋀^(Fin (2 * w) ⊕ Fin n)]→ₗ[ℂ] ℂ)
    (Matrix.fromCols (C.submatrix id (Fin.castAdd n)) (C.submatrix id (Fin.natAdd (2 * w))))).toMultilinearMap.compLinearMap
      (fun t => scalarComplexAugmentedRowMap θ z t)

theorem complexScalar_word_minor_multilinear_evaluation {w n m r : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r)
    (x : Fin n → Fin (2 * w + 1) → ℂ) :
    complexScalarWordMinorMultilinearForm θ z e I J
      (fun t k => Option.elim k (1 : ℂ) (fun k => x t k)) =
      scalarWordMinorPolynomial (complexRectangularNoise θ x) z e I J := by
  let C := ((scalarSplitBoundary (n := n) (coordinateExteriorFrame I).transpose
    (coordinateExteriorFrame J).transpose).submatrix e id)
  change (Matrix.fromRows
    (Matrix.fromCols (C.submatrix id (Fin.castAdd n)) (C.submatrix id (Fin.natAdd (2 * w))))
    (fun t => scalarComplexAugmentedRowMap θ z t
      (fun k => Option.elim k (1 : ℂ) (fun k => x t k)))).det =
    (scalarBoundaryCompletionMatrix (complexRectangularNoise θ x) z C).det
  congr 1
  ext i j
  cases i with
  | inl i => cases j <;> rfl
  | inr t =>
    rw [Matrix.fromRows_apply_inr, scalar_complex_augmented_row_apply]
    cases j <;> rfl

end PeriodicBands
