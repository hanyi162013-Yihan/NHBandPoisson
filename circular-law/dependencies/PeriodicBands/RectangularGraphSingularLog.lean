module

public import PeriodicBands.OrderedRegularizedSingularLog
public import PeriodicBands.RectangularVolumeCompensation
public import PeriodicBands.SingularValueCompositionBounds
public import PeriodicBands.MaximalColumnMinor

/-! # Rectangular graph volume in ordered singular coordinates -/

@[expose] public section
noncomputable section
open Matrix Module
open scoped BigOperators
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem rectangular_graph_gram_ordered_det {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    (1 + A.conjTranspose * A).det =
      ∏ i : Fin (Fintype.card κ), ((1 + matrixSingularValues A i ^ 2 : ℝ) : ℂ) := by
  have hn : finrank ℂ (EuclideanSpace ℂ κ) = Fintype.card κ := by simp
  let T := A.toEuclideanLin
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  have hMap : (1 + A.conjTranspose * A).toEuclideanLin =
      LinearMap.id + T.adjoint ∘ₗ T := by
    have hAdd (B C : Matrix κ κ ℂ) : (B + C).toEuclideanLin = B.toEuclideanLin + C.toEuclideanLin := by
      simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, map_add]
    rw [hAdd, to_euclidean_lin_one, to_euclidean_lin_adjoint_self]
  have hDiag : LinearMap.toMatrix b.toBasis b.toBasis (1 + A.conjTranspose * A).toEuclideanLin =
      Matrix.diagonal (fun i : Fin (Fintype.card κ) => ((1 + matrixSingularValues A i ^ 2 : ℝ) : ℂ)) := by
    rw [hMap, map_add, LinearMap.toMatrix_id, T.isSymmetric_adjoint_comp_self.toMatrix_eigenvectorBasis hn]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.ofReal_add, Complex.ofReal_one]
      rw [show matrixSingularValues A i ^ 2 = T.isSymmetric_adjoint_comp_self.eigenvalues hn i from
        T.sq_singularValues_fin hn i]
      simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
    · simp [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hDet := congrArg Matrix.det hDiag
  rw [LinearMap.det_toMatrix, to_euclidean_lin_det, Matrix.det_diagonal] at hDet
  exact hDet

theorem rectangularGraphLogVolume_singular_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    rectangularGraphLogVolume A = (∑ i : Fin (Fintype.card κ), Real.log (1 + matrixSingularValues A i ^ 2)) / 2 := by
  rw [rectangularGraphLogVolume_column_gram, rectangular_graph_gram_ordered_det,
    ← Complex.ofReal_prod, Complex.ofReal_re, Real.log_prod
      (fun (i : Fin (Fintype.card κ)) _ => (by positivity : (1 + matrixSingularValues A i ^ 2) ≠ 0))]

theorem rectangular_graph_volume_precomp_contraction {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin r) ℂ) (hrm : r ≤ m)
    (hB : ∀ x : EuclideanSpace ℂ (Fin r), ‖B.toEuclideanLin x‖ ≤ ‖x‖) :
    rectangularGraphLogVolume (A * B) ≤ rectangularGraphLogVolume A := by
  have hSing (i : ℕ) : matrixSingularValues (A * B) i ≤ matrixSingularValues A i := by
    simpa only [matrixSingularValues, to_euclidean_lin_mul] using!
      singular_value_precomp_contraction_le A.toEuclideanLin B.toEuclideanLin hB i
  have hLog (i : ℕ) : Real.log (1 + matrixSingularValues (A * B) i ^ 2) ≤
      Real.log (1 + matrixSingularValues A i ^ 2) := by
    exact Real.log_le_log (by positivity) (add_le_add (le_refl _) (pow_le_pow_left₀
      ((A * B).toEuclideanLin.singularValues_nonneg _) (hSing i) 2))
  have hSum : (∑ i ∈ Finset.range r, Real.log (1 + matrixSingularValues (A * B) i ^ 2)) ≤
      (∑ i ∈ Finset.range m, Real.log (1 + matrixSingularValues A i ^ 2)) :=
    (Finset.sum_le_sum (fun i _ => hLog i)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrm) (fun i _ _ =>
      Real.log_nonneg (by nlinarith [sq_nonneg (matrixSingularValues A i)])))
  rw [rectangularGraphLogVolume_singular_sum, rectangularGraphLogVolume_singular_sum]
  have hLeft := Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log (1 + matrixSingularValues (A * B) i ^ 2))
    (Fintype.card (Fin r))
  have hRight := Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log (1 + matrixSingularValues A i ^ 2))
    (Fintype.card (Fin m))
  rw [hLeft, hRight]
  simpa only [Fintype.card_fin] using! div_le_div_of_nonneg_right hSum (by norm_num : (0 : ℝ) ≤ 2)

theorem orthonormal_frame_euclidean_norm {m r : ℕ} (Q : Matrix (Fin m) (Fin r) ℂ)
    (hQ : Q.conjTranspose * Q = 1) (x : EuclideanSpace ℂ (Fin r)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  let T : EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) := Q.toEuclideanLin
  have hGram : T.adjoint ∘ₗ T = LinearMap.id := by
    rw [← to_euclidean_lin_adjoint_self, hQ, to_euclidean_lin_one]
  have hInner : ∀ u v : EuclideanSpace ℂ (Fin r), inner ℂ (T u) (T v) = inner ℂ u v := by
    intro u v
    have h : T.adjoint (T v) = v := congrArg (fun f => f v) hGram
    rw [← LinearMap.adjoint_inner_right T u (T v), h]
  exact (LinearMap.norm_map_iff_inner_map_map T).mpr hInner x

theorem rectangular_graph_volume_frame_compression {n m r : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ)
    (hQ : Q.conjTranspose * Q = 1) :
    rectangularGraphLogVolume (A * Q) ≤ rectangularGraphLogVolume A := by
  obtain ⟨c, hc, _⟩ := coisometry_has_nonsingular_column_minor Q.conjTranspose
    (by simpa only [Matrix.conjTranspose_conjTranspose] using! hQ)
  have hrm : r ≤ m := by simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective c hc
  exact rectangular_graph_volume_precomp_contraction A Q hrm (fun x => (orthonormal_frame_euclidean_norm Q hQ x).le)

end PeriodicBands
