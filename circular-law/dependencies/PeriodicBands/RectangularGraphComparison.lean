module

public import PeriodicBands.FrameGramLogVolume

/-! # Rectangular graph costs under row reindexing, addition and norm domination -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

theorem rectangular_graph_volume_row_equiv {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (A : Matrix ι κ ℂ) (e : ν ≃ ι) :
    rectangularGraphLogVolume (A.submatrix e id) = rectangularGraphLogVolume A := by
  have hGram : (A.submatrix e id).conjTranspose * A.submatrix e id = A.conjTranspose * A := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e (fun k => star (A k i) * A k j)
  rw [rectangularGraphLogVolume_column_gram, rectangularGraphLogVolume_column_gram, hGram]

theorem padRectangularColumns_add {w r : ℕ} (A B : Matrix (Fin w) (Fin r) ℂ) :
    padRectangularColumns (A + B) = padRectangularColumns A + padRectangularColumns B := by
  ext i j
  by_cases hj : j.val < r <;> simp [padRectangularColumns, padRectangularRows, Matrix.conjTranspose_apply, hj]

theorem rectangular_graph_volume_add_le {w r : ℕ} (A B : Matrix (Fin w) (Fin r) ℂ) (hrw : r ≤ w) :
    rectangularGraphLogVolume (A + B) ≤ rectangularGraphLogVolume A + rectangularGraphLogVolume B + (w : ℝ) * Real.log 2 := by
  rw [← padRectangularColumns_graphLogVolume hrw (A + B), padRectangularColumns_add]
  simpa only [padRectangularColumns_graphLogVolume hrw, Fintype.card_fin] using!
    graphLogVolume_add_le (padRectangularColumns A) (padRectangularColumns B)

theorem rectangular_graph_volume_add_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (A B : Matrix ι (Fin r) ℂ) (hr : r ≤ Fintype.card ι) :
    rectangularGraphLogVolume (A + B) ≤ rectangularGraphLogVolume A + rectangularGraphLogVolume B +
      (Fintype.card ι : ℝ) * Real.log 2 := by
  let e := (Fintype.equivFin ι).symm
  have h := rectangular_graph_volume_add_le (A.submatrix e id) (B.submatrix e id) hr
  have hSum : A.submatrix e id + B.submatrix e id = (A + B).submatrix e id := rfl
  rw [hSum, rectangular_graph_volume_row_equiv, rectangular_graph_volume_row_equiv,
    rectangular_graph_volume_row_equiv] at h
  exact h

theorem rectangular_graph_volume_norm_domination {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {r : ℕ} (A : Matrix ι (Fin r) ℂ) (B : Matrix κ (Fin r) ℂ)
    (hAB : ∀ x : EuclideanSpace ℂ (Fin r), ‖A.toEuclideanLin x‖ ≤ ‖B.toEuclideanLin x‖) :
    rectangularGraphLogVolume A ≤ rectangularGraphLogVolume B := by
  have hSing := singular_values_mono_of_norm A.toEuclideanLin B.toEuclideanLin hAB
  rw [rectangularGraphLogVolume_singular_sum, rectangularGraphLogVolume_singular_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Finset.sum_le_sum
  intro i _
  exact Real.log_le_log (by positivity) (add_le_add (le_refl _) (pow_le_pow_left₀
    (A.toEuclideanLin.singularValues_nonneg _) (hSing i) 2))

theorem split_frame_lower_norm_contraction {m n r : ℕ}
    (P : Matrix (Fin m) (Fin r) ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (hFrame : P.conjTranspose * P + Q.conjTranspose * Q = 1)
    (x : EuclideanSpace ℂ (Fin r)) : ‖Q.toEuclideanLin x‖ ≤ ‖x‖ := by
  have hAdd (A B : Matrix (Fin r) (Fin r) ℂ) : (A + B).toEuclideanLin = A.toEuclideanLin + B.toEuclideanLin := by
    simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, map_add]
  have hOp : P.toEuclideanLin.adjoint ∘ₗ P.toEuclideanLin + Q.toEuclideanLin.adjoint ∘ₗ Q.toEuclideanLin = LinearMap.id := by
    rw [← to_euclidean_lin_adjoint_self, ← to_euclidean_lin_adjoint_self, ← hAdd, hFrame, to_euclidean_lin_one]
  have hScalar := congrArg (fun T : EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin r) => (inner ℂ x (T x)).re) hOp
  simp only [LinearMap.add_apply, inner_add_right, Complex.add_re, LinearMap.id_apply] at hScalar
  rw [adjoint_self_rayleigh_eq_norm_sq, adjoint_self_rayleigh_eq_norm_sq] at hScalar
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hScalar
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [sq_nonneg ‖P.toEuclideanLin x‖]

theorem split_frame_right_product_graph_bound {m n r : ℕ}
    (P : Matrix (Fin m) (Fin r) ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (hFrame : P.conjTranspose * P + Q.conjTranspose * Q = 1) (E : Matrix (Fin r) (Fin r) ℂ) :
    rectangularGraphLogVolume (Q * E) ≤ graphLogVolume E := by
  rw [← rectangularGraphLogVolume_square_eq]
  apply rectangular_graph_volume_norm_domination
  intro x
  simpa only [to_euclidean_lin_mul, LinearMap.comp_apply] using!
    split_frame_lower_norm_contraction P Q hFrame (E.toEuclideanLin x)

theorem frame_gram_log_volume_le_graph {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (N : Matrix ι κ ℂ) (hN : (N.conjTranspose * N).PosDef) :
    frameGramLogVolume N ≤ rectangularGraphLogVolume N := by
  let G := N.conjTranspose * N
  have hG : G.PosDef := hN
  have hPos : 0 < G.det.re := (RCLike.pos_iff.mp hG.det_pos).1
  have hDet : G.det.re = ∏ i, hG.isHermitian.eigenvalues i := by
    rw [hG.isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hAdd : (1 + G).det.re = ∏ i, (1 + hG.isHermitian.eigenvalues i) := by
    rw [hermitian_det_one_add_eigenproduct G hG.isHermitian]
    simp_rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_add]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hBound : G.det.re ≤ (1 + G).det.re := by
    rw [hDet, hAdd]
    exact Finset.prod_le_prod₀ (fun i _ => hG.posSemidef.eigenvalues_nonneg i) (fun i _ => by linarith)
  rw [rectangularGraphLogVolume_column_gram]
  exact div_le_div_of_nonneg_right (Real.log_le_log hPos hBound) (by norm_num)

end PeriodicBands
