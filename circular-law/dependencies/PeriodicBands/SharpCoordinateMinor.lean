module

public import PeriodicBands.FrameCoordinateMinor

/-! # The binomial determinant and logarithmic cost of a maximal coordinate minor -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem coisometry_maximal_minor_square_budget {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) (c : Fin r → Fin k)
    (hMax : ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖) :
    1 ≤ (k.choose r : ℝ) * ‖(P.submatrix id c).det‖ ^ 2 := by
  classical
  let e := ofFinEmbEquiv.symm (fullFiniteRowSet r)
  let ep : Equiv.Perm (Fin r) := Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
  have hEach (t : Set.powersetCard (Fin k) r) :
      ‖minor r P (fullFiniteRowSet r) t‖ ≤ ‖(P.submatrix id c).det‖ := by
    let d := ofFinEmbEquiv.symm t
    have hPerm := norm_det_submatrix_equiv_equiv_complex ep (Equiv.refl _) (P.submatrix id d)
    exact hPerm.trans_le (hMax d)
  have hCard : Fintype.card (Set.powersetCard (Fin k) r) = k.choose r := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      (Set.powersetCard.card (α := Fin k) (n := r))
  rw [← coisometry_column_minor_square_sum P hP]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hEach t) 2)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard] using! h

theorem coisometry_maximal_minor_choose_lower_bound {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) (c : Fin r → Fin k)
    (hMax : ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖) :
    1 / Real.sqrt (k.choose r : ℝ) ≤ ‖(P.submatrix id c).det‖ := by
  obtain ⟨d, hd, _⟩ := coisometry_has_nonsingular_column_minor P hP
  have hrk : r ≤ k := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective d hd
  have hChoose : (0 : ℝ) < k.choose r := by exact_mod_cast Nat.choose_pos hrk
  have hRoot : 0 < Real.sqrt (k.choose r : ℝ) := Real.sqrt_pos.mpr hChoose
  have hBudget := coisometry_maximal_minor_square_budget P hP c hMax
  have hSq : (Real.sqrt (k.choose r : ℝ) * ‖(P.submatrix id c).det‖) ^ 2 =
      (k.choose r : ℝ) * ‖(P.submatrix id c).det‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hChoose.le]
  rw [← hSq] at hBudget
  have hProd : 1 ≤ Real.sqrt (k.choose r : ℝ) * ‖(P.submatrix id c).det‖ := by
    nlinarith [mul_nonneg hRoot.le (norm_nonneg (P.submatrix id c).det)]
  exact (div_le_iff₀ hRoot).mpr (by simpa only [mul_comm] using! hProd)

theorem coisometry_maximal_minor_log_lower_bound {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) (c : Fin r → Fin k)
    (hMax : ∀ d : Fin r → Fin k, ‖(P.submatrix id d).det‖ ≤ ‖(P.submatrix id c).det‖) :
    -(Real.log (k.choose r : ℝ) / 2) ≤ Real.log ‖(P.submatrix id c).det‖ := by
  obtain ⟨d, hd, _⟩ := coisometry_has_nonsingular_column_minor P hP
  have hrk : r ≤ k := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective d hd
  have hChoose : (0 : ℝ) < k.choose r := by exact_mod_cast Nat.choose_pos hrk
  have hCut := coisometry_maximal_minor_choose_lower_bound P hP c hMax
  have hNorm : 0 < ‖(P.submatrix id c).det‖ :=
    (div_pos zero_lt_one (Real.sqrt_pos.mpr hChoose)).trans_le hCut
  have hLog := Real.log_le_log zero_lt_one (coisometry_maximal_minor_square_budget P hP c hMax)
  rw [Real.log_one, Real.log_mul hChoose.ne' (sq_pos_of_pos hNorm).ne', Real.log_pow] at hLog
  norm_num only [Nat.cast_ofNat] at hLog
  linarith

end PeriodicBands
