module

public import PeriodicBands.ScalarBoundaryCompletion
public import PeriodicBands.SplitTrajectoryBoundary
public import PeriodicBands.BoundaryCompoundCoefficientEnergy
public import PeriodicBands.FiniteClearedWordEnergy

/-! # Literal polynomial recurrence-completion minors have exactly the cleared exterior word energy -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

def scalarWordMinorPolynomial {w n m r : ℕ}
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) :
    Matrix (Set.powersetCard (Fin (2 * w)) m) (Set.powersetCard (Fin (2 * w)) r) ℂ :=
  fun I J => (scalarBoundaryCompletionMatrix a z
    ((scalarSplitBoundary (n := n) (coordinateExteriorFrame I).transpose
      (coordinateExteriorFrame J).transpose).submatrix e id)).det

theorem coordinate_exterior_frame_transpose_mul {d r s : ℕ}
    (I : Set.powersetCard (Fin d) r) (A : Matrix (Fin d) (Fin s) ℂ) :
    (coordinateExteriorFrame I).transpose * A = A.submatrix (ofFinEmbEquiv.symm I) id := by
  ext i j
  simp [coordinateExteriorFrame, Matrix.mul_apply, Matrix.one_apply]

theorem scalar_word_minor_polynomial_factorization {w n m r : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (hβ : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0)
    (h : r + m = Fintype.card (Fin (2 * w)))
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) :
    scalarWordMinorPolynomial a z e = (∏ t, a t ⟨2 * w, by omega⟩) •
      boundaryCompoundCoefficient h e (scalarWordPrefix (scalarFiniteRowAt a) z n) := by
  ext I J
  rw [scalarWordMinorPolynomial, scalar_split_boundary_completion_determinant hw a z hβ,
    coordinate_left_boundary_determinant h e I, coordinate_exterior_frame_transpose_mul]
  rfl

theorem scalar_word_minor_polynomial_energy {w n m r : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (hβ : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0)
    (h : r + m = Fintype.card (Fin (2 * w)))
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r)) :
    EllipticLaw.matrixFrobeniusSq (scalarWordMinorPolynomial a z e) =
      EllipticLaw.matrixFrobeniusSq (scalarClearedWordPrefix (scalarFiniteRowAt a) z r n) := by
  rw [scalar_word_minor_polynomial_factorization hw a z hβ h e,
    matrix_frobenius_sq_smul, boundary_compound_coefficient_energy h e,
    finite_cleared_word_energy_factorization]
  rw [norm_prod, Finset.prod_pow]

end PeriodicBands
