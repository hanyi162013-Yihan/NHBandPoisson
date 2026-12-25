module

public import PeriodicBands.CompoundGramDiagonalization
public import PeriodicBands.ScaledDiagonalGram

/-! # Bounds on every actual decomposable unit frame control every vector of a scalar compound -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 3000000

theorem scaled_compound_frame_energy_testing {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (c : ℂ)
    {l u : ℝ}
    (hFrames : ∀ Q : Matrix (Fin d) (Fin r) ℂ, Q.conjTranspose * Q = 1 →
      l ≤ ‖(c • compound r A).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 ∧
      ‖(c • compound r A).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 ≤ u)
    (x : EuclideanSpace ℂ (Set.powersetCard (Fin d) r)) :
    l * ‖x‖ ^ 2 ≤ ‖(c • compound r A).toEuclideanLin x‖ ^ 2 ∧
      ‖(c • compound r A).toEuclideanLin x‖ ^ 2 ≤ u * ‖x‖ ^ 2 := by
  obtain ⟨U, v, hU, hDiag⟩ := compound_gram_unitary_diagonalization r A
  let V := compound r U
  let M := (c • compound r A) * V
  have hV : V.conjTranspose * V = 1 := compound_orthonormal_columns r U hU
  have hVright : V * V.conjTranspose = 1 := matrix_orthonormal_square_right_inverse V hV
  have hM : M.conjTranspose * M = Matrix.diagonal (fun i => (star c * c) * v i) := by
    have h := matrix_scaled_diagonal_gram (compound r A * compound r U) v hDiag c
    simpa only [M, V, Matrix.smul_mul] using h
  have hColumns : ∀ I : Set.powersetCard (Fin d) r,
      l ≤ ‖M.toEuclideanLin (EuclideanSpace.single I 1)‖ ^ 2 ∧
        ‖M.toEuclideanLin (EuclideanSpace.single I 1)‖ ^ 2 ≤ u := by
    intro I
    have h := hFrames (U * coordinateExteriorFrame I) (unitary_selected_frame_gram U hU I)
    rw [selected_frame_exterior_compound_column] at h
    simpa only [M, V, to_euclidean_lin_mul, LinearMap.comp_apply] using h
  let w := V.conjTranspose.toEuclideanLin x
  have hx : V.toEuclideanLin w = x := by
    change V.toEuclideanLin (V.conjTranspose.toEuclideanLin x) = x
    rw [← LinearMap.comp_apply, ← to_euclidean_lin_mul, hVright, to_euclidean_lin_one]
    rfl
  have hw : ‖w‖ = ‖x‖ := matrix_orthonormal_columns_norm V.conjTranspose
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hVright) x
  have h := matrix_diagonal_gram_energy_bounds M _ hM hColumns w
  simpa only [M, to_euclidean_lin_mul, LinearMap.comp_apply, hx, hw] using h

end PeriodicBands
