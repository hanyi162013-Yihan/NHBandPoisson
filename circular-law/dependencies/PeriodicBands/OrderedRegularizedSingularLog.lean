module

public import PeriodicBands.MatrixSingularLogDecomposition
public import EllipticLaw.Appendix.RegularizedHeightTrace

/-! # The exact regularized logarithm in actual ordered singular coordinates -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Module
open scoped BigOperators
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem to_euclidean_lin_det (A : Matrix ι ι ℂ) : A.toEuclideanLin.det = A.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem regularizedGram_euclidean (A : Matrix ι ι ℂ) (η : ℝ) :
    (regularizedGram A η).toEuclideanLin = A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin +
      ((η ^ 2 : ℝ) : ℂ) • (LinearMap.id : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) := by
  have hAdd (B C : Matrix ι ι ℂ) : (B + C).toEuclideanLin = B.toEuclideanLin + C.toEuclideanLin := by
    simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, map_add]
  have hSmul (c : ℂ) (B : Matrix ι ι ℂ) : (c • B).toEuclideanLin = c • B.toEuclideanLin := by
    simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, map_smul]
  rw [regularizedGram, hAdd, hSmul, to_euclidean_lin_adjoint_self, to_euclidean_lin_one,
    Complex.ofReal_pow]

theorem regularizedGram_ordered_singular_det (A : Matrix ι ι ℂ) (η : ℝ) :
    (regularizedGram A η).det =
      ∏ i : Fin (Fintype.card ι), ((matrixSingularValues A i ^ 2 + η ^ 2 : ℝ) : ℂ) := by
  have hn : finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := by simp
  let T := A.toEuclideanLin
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  have hDiag : LinearMap.toMatrix b.toBasis b.toBasis (regularizedGram A η).toEuclideanLin =
      Matrix.diagonal (fun i : Fin (Fintype.card ι) => ((matrixSingularValues A i ^ 2 + η ^ 2 : ℝ) : ℂ)) := by
    rw [regularizedGram_euclidean, map_add, map_smul, LinearMap.toMatrix_id]
    change LinearMap.toMatrix b.toBasis b.toBasis (T.adjoint ∘ₗ T) +
      ((η ^ 2 : ℝ) : ℂ) • 1 = _
    rw [T.isSymmetric_adjoint_comp_self.toMatrix_eigenvectorBasis hn]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Complex.ofReal_add]
      rw [show matrixSingularValues A i ^ 2 = T.isSymmetric_adjoint_comp_self.eigenvalues hn i from
        T.sq_singularValues_fin hn i]
      simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
    · simp [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, hij]
  calc
    _ = LinearMap.det (regularizedGram A η).toEuclideanLin := (to_euclidean_lin_det _).symm
    _ = (LinearMap.toMatrix b.toBasis b.toBasis (regularizedGram A η).toEuclideanLin).det :=
      (LinearMap.det_toMatrix b.toBasis _).symm
    _ = _ := by rw [hDiag, Matrix.det_diagonal]

theorem regularizedGram_ordered_singular_real_det (A : Matrix ι ι ℂ) (η : ℝ) :
    (regularizedGram A η).det.re =
      ∏ i : Fin (Fintype.card ι), (matrixSingularValues A i ^ 2 + η ^ 2) := by
  rw [regularizedGram_ordered_singular_det, ← Complex.ofReal_prod, Complex.ofReal_re]

theorem regularizedLogDet_ordered_singular_sum (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    regularizedLogDet A η =
      (∑ i : Fin (Fintype.card ι), Real.log (matrixSingularValues A i ^ 2 + η ^ 2)) /
        (2 * Fintype.card ι) := by
  rw [regularizedLogDet, regularizedGram_ordered_singular_real_det,
    Real.log_prod (fun i _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)).ne')]

theorem regularizedLogDet_gap_singular_sum (A : Matrix ι ι ℂ) (hA : A.det ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    regularizedLogDet A η - Real.log ‖A.det‖ / Fintype.card ι =
      (∑ i : Fin (Fintype.card ι),
        (Real.log (matrixSingularValues A i ^ 2 + η ^ 2) / 2 - Real.log (matrixSingularValues A i))) /
        Fintype.card ι := by
  rw [regularizedLogDet_ordered_singular_sum A hη, ← matrix_singular_log_sum A hA]
  have hCoeff (a b c : ℝ) : a / (2 * c) - b / c = (a / 2 - b) / c := by ring
  rw [hCoeff, Finset.sum_sub_distrib, Finset.sum_div]

theorem sum_range_reverse_fin (M : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range M, f (M - j - 1)) = ∑ i : Fin M, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin M, f (Fin.rev i) := by
      apply Finset.sum_congr rfl
      intro i hi
      change f (M - i.val - 1) = _
      rw [show M - i.val - 1 = (Fin.rev i).val by rw [Fin.val_rev]; omega]
    _ = _ := Equiv.sum_comp Fin.revPerm (fun i : Fin M => f i)

end PeriodicBands
