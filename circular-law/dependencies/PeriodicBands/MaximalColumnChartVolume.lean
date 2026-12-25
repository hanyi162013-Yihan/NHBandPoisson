module

public import PeriodicBands.FrameCoordinateMinor
public import PeriodicBands.FrameExteriorCoordinates
public import PeriodicBands.CramerColumnChart
public import PeriodicBands.RightInverseGramBound

/-! # A maximum-volume coordinate chart has an exponential row-volume budget -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem rectangular_row_gram_minor_square_sum {r k : ℕ} (P : Matrix (Fin r) (Fin k) ℂ) :
    (∑ t : Set.powersetCard (Fin k) r, ‖minor r P (fullFiniteRowSet r) t‖ ^ 2) =
      (P * P.conjTranspose).det.re := by
  have h := minor_mul r P P.conjTranspose (fullFiniteRowSet r) (fullFiniteRowSet r)
  rw [full_finite_minor_eq_det] at h
  simp only [rectangular_minor_conjTranspose, Complex.star_def, Complex.mul_conj] at h
  have hReal := congrArg Complex.reCLM h
  simpa only [map_sum, Complex.reCLM_apply, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hReal.symm

theorem maximal_column_chart_pivot_identity {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k)
    (hDet : (P.submatrix id c).det ≠ 0) : (maximalColumnChart P c).submatrix id c = 1 := by
  unfold maximalColumnChart
  rw [Matrix.submatrix_mul _ _ id id c Function.bijective_id]
  simp only [Matrix.submatrix_id_id]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet)

theorem maximal_column_chart_minor_bound {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k)
    (hDet : (P.submatrix id c).det ≠ 0)
    (hMax : ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖)
    (d : Fin r → Fin k) : ‖((maximalColumnChart P c).submatrix id d).det‖ ≤ 1 := by
  unfold maximalColumnChart
  rw [Matrix.submatrix_mul _ _ id id d Function.bijective_id]
  simp only [Matrix.submatrix_id_id, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    norm_mul, norm_inv]
  rw [inv_mul_eq_div, div_le_one (norm_pos_iff.mpr hDet)]
  exact hMax d

theorem maximal_column_chart_row_gram_det_bound {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k)
    (hDet : (P.submatrix id c).det ≠ 0)
    (hMax : ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖) :
    (maximalColumnChart P c * (maximalColumnChart P c).conjTranspose).det.re ≤ (k.choose r : ℝ) := by
  classical
  let A := maximalColumnChart P c
  let e := ofFinEmbEquiv.symm (fullFiniteRowSet r)
  let ep : Equiv.Perm (Fin r) := Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
  have hEach (t : Set.powersetCard (Fin k) r) : ‖minor r A (fullFiniteRowSet r) t‖ ≤ 1 := by
    let d := ofFinEmbEquiv.symm t
    have hPerm := norm_det_submatrix_equiv_equiv_complex ep (Equiv.refl _) (A.submatrix id d)
    exact hPerm.trans_le (maximal_column_chart_minor_bound P c hDet hMax d)
  have hCard : Fintype.card (Set.powersetCard (Fin k) r) = k.choose r := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      (Set.powersetCard.card (α := Fin k) (n := r))
  rw [← rectangular_row_gram_minor_square_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hEach t) 2)
  simpa only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hCard] using h

theorem maximal_column_chart_row_log_volume_bound {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (c : Fin r → Fin k)
    (hDet : (P.submatrix id c).det ≠ 0)
    (hMax : ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖) :
    rectangularLogVolume (maximalColumnChart P c) ≤ (k : ℝ) * Real.log 2 / 2 := by
  let A := maximalColumnChart P c
  let B := (1 : Matrix (Fin k) (Fin k) ℂ).submatrix id c
  have hAB : A * B = 1 := by
    rw [show B = (1 : Matrix (Fin k) (Fin k) ℂ).submatrix (Equiv.refl _) c from rfl,
      Matrix.mul_submatrix_one]
    exact maximal_column_chart_pivot_identity P c hDet
  have hPos := RCLike.pos_iff.mp (right_inverse_row_gram_posDef A B hAB).det_pos
  have hBound := (maximal_column_chart_row_gram_det_bound P c hDet hMax).trans
    (show (k.choose r : ℝ) ≤ (2 : ℝ) ^ k by exact_mod_cast Nat.choose_le_two_pow k r)
  have hLog := Real.log_le_log hPos.1 hBound
  rw [Real.log_pow] at hLog
  unfold rectangularLogVolume
  exact div_le_div_of_nonneg_right hLog (by norm_num)

end PeriodicBands
