module

public import PeriodicBands.ScalarMiddleWordIdentity

/-! # The chronological scalar-cleared exterior word has exactly the D.20 clearing -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem matrix_equiv_submatrix_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι ι ℂ) (e : κ ≃ ι) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  change (∑ k, A (e i) k * B k (e j)) = ∑ l, A (e i) (e l) * B (e l) (e j)
  exact (Equiv.sum_comp e (fun k => A (e i) k * B k (e j))).symm

def scalarMiddleExteriorPrefix {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (r : ℕ) :
    ℕ → Matrix (Set.powersetCard (Fin w ⊕ Fin w) r) (Set.powersetCard (Fin w ⊕ Fin w) r) ℂ
  | 0 => letI := twoBlockFrameOrder w; compound r 1
  | n + 1 =>
    letI := twoBlockFrameOrder w
    ((scalarMiddleRowAt a n) ⟨2 * w, by omega⟩ •
      compound r ((scalarRecurrenceTransfer (scalarMiddleRowAt a n) z).submatrix
        (scalarTwoBlockIndexEquiv w) (scalarTwoBlockIndexEquiv w))) * scalarMiddleExteriorPrefix a z r n

theorem scalar_middle_exterior_prefix_factorization {w : ℕ}
    (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (r n : ℕ) :
    scalarMiddleExteriorPrefix a z r n =
      letI := twoBlockFrameOrder w
      (∏ i ∈ Finset.range n, (scalarMiddleRowAt a i) ⟨2 * w, by omega⟩) •
        compound r ((scalarTransferPrefix a z n).submatrix (scalarTwoBlockIndexEquiv w) (scalarTwoBlockIndexEquiv w)) := by
  letI := twoBlockFrameOrder w
  induction n with
  | zero =>
    have hOne : (1 : Matrix (Fin (2 * w)) (Fin (2 * w)) ℂ).submatrix
        (scalarTwoBlockIndexEquiv w) (scalarTwoBlockIndexEquiv w) = 1 := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply, (scalarTwoBlockIndexEquiv w).injective.eq_iff]
    simp only [scalarMiddleExteriorPrefix, scalarTransferPrefix, Finset.range_zero, Finset.prod_empty, one_smul, hOne]
  | succ n ih =>
    rw [scalarMiddleExteriorPrefix, ih]
    simp only [scalarTransferPrefix, Finset.prod_range_succ, matrix_equiv_submatrix_mul, compound_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem scalar_middle_endpoint_product {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) :
    (∏ i ∈ Finset.range w, (scalarMiddleRowAt a i) ⟨2 * w, by omega⟩) = (scalarMiddleRightPanel a).det := by
  rw [scalar_middle_right_det, ← Fin.prod_univ_eq_prod_range
    (fun i => (scalarMiddleRowAt a i) ⟨2 * w, by omega⟩) w]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [scalarMiddleRowAt, i.isLt, dite_true]

theorem scalar_middle_chronological_cleared_exterior_identity {w : ℕ} (hw : 0 < w)
    (a : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ) (r : ℕ)
    (hRight : ∀ i, a i ⟨2 * w, by omega⟩ ≠ 0) :
    scalarMiddleExteriorPrefix a z r w =
      letI := twoBlockFrameOrder w
      clearedExteriorFrameOperator (scalarMiddleRightPanel a).det r
        (freshMiddleTransfer (scalarMiddleRightPanel a) (scalarMiddleLeftPanel a) (scalarMiddleSquare a) z) := by
  letI := twoBlockFrameOrder w
  rw [scalar_middle_exterior_prefix_factorization, scalar_middle_endpoint_product,
    scalar_middle_word_identity_D20 hw a z hRight]
  rfl

end PeriodicBands
