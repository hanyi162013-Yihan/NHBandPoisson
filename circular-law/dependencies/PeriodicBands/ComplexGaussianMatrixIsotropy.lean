module

public import PeriodicBands.ComplexGaussianFrameLaw
public import PeriodicBands.EuclideanRowRestriction

/-! # The actual Gaussian frame law is invariant under its concrete unitary matrix action -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

def complexUnitaryMatrix {d : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.toEuclideanLin.symm U.toLinearEquiv.toLinearMap

theorem complex_unitary_matrix_gram {d : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    (complexUnitaryMatrix U).conjTranspose * complexUnitaryMatrix U = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [to_euclidean_lin_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, to_euclidean_lin_one]
  unfold complexUnitaryMatrix
  rw [LinearEquiv.apply_symm_apply]
  exact U.toLinearIsometry.adjoint_comp_self'

theorem complex_gaussian_left_action_eq_mul {d r : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) (M : Matrix (Fin d) (Fin r) ℂ) :
    complexGaussianLeftAction U M = complexUnitaryMatrix U * M := by
  ext i j
  let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun k => M k j)
  have h : (complexUnitaryMatrix U).toEuclideanLin v = U v := by
    unfold complexUnitaryMatrix
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hEntry := congrArg (fun u : EuclideanSpace ℂ (Fin d) => u i) h
  rw [to_euclidean_lin_apply_entry] at hEntry
  change U v i = ∑ k, complexUnitaryMatrix U i k * M k j
  exact hEntry.symm

theorem complex_gaussian_matrix_unitary_measurePreserving {d r : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    MeasurePreserving (fun M : Matrix (Fin d) (Fin r) ℂ => complexUnitaryMatrix U * M)
      (complexGaussianMatrixLaw d r) (complexGaussianMatrixLaw d r) := by
  have hFun : complexGaussianLeftAction (r := r) U = (fun M => complexUnitaryMatrix U * M) :=
    funext (complex_gaussian_left_action_eq_mul U)
  rw [← hFun]
  exact complex_gaussian_matrix_left_action_measurePreserving U

end PeriodicBands
