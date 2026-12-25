module

public import PeriodicBands.MaximalColumnMinor
public import PeriodicBands.SortedRowMinor
public import Mathlib.Data.Nat.Choose.Bounds

/-! # A coordinate minor of an actual frame has only exponential cost -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem rectangular_minor_conjTranspose {r k a : ℕ} (P : Matrix (Fin r) (Fin k) ℂ)
    (s : Set.powersetCard (Fin k) a) (t : Set.powersetCard (Fin r) a) :
    minor a P.conjTranspose s t = star (minor a P t s) := by
  unfold minor
  rw [← Matrix.det_conjTranspose]
  congr 1

theorem coisometry_column_minor_square_sum {r k : ℕ} (P : Matrix (Fin r) (Fin k) ℂ)
    (hP : P * P.conjTranspose = 1) :
    (∑ t : Set.powersetCard (Fin k) r, ‖minor r P (fullFiniteRowSet r) t‖ ^ 2) = 1 := by
  have h := minor_mul r P P.conjTranspose (fullFiniteRowSet r) (fullFiniteRowSet r)
  rw [hP, fullFiniteRowSet_identity_minor] at h
  simp only [rectangular_minor_conjTranspose, Complex.star_def, Complex.mul_conj] at h
  have hReal := congrArg Complex.re h
  simp only [Complex.one_re] at hReal
  rw [← Complex.reCLM_apply, map_sum] at hReal
  simpa only [Complex.reCLM_apply, Complex.one_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hReal.symm

theorem coisometry_has_exponentially_large_column_minor {r k : ℕ}
    (P : Matrix (Fin r) (Fin k) ℂ) (hP : P * P.conjTranspose = 1) :
    ∃ c : Fin r ↪o Fin k,
      Real.exp (-(Real.log 2 / 2) * k) ≤ ‖(P.submatrix id c).det‖ := by
  classical
  obtain ⟨c₀, hc₀, _⟩ := coisometry_has_nonsingular_column_minor P hP
  have hLe : r ≤ k := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c₀ hc₀
  letI : Nonempty (Set.powersetCard (Fin k) r) := Set.powersetCard.nonempty_iff.mpr (by simpa using hLe)
  obtain ⟨t, _, hMax⟩ := Finset.univ.exists_max_image (fun t : Set.powersetCard (Fin k) r =>
    ‖minor r P (fullFiniteRowSet r) t‖) Finset.univ_nonempty
  have hSum := coisometry_column_minor_square_sum P hP
  have hCard : Fintype.card (Set.powersetCard (Fin k) r) = k.choose r := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      (Set.powersetCard.card (α := Fin k) (n := r))
  have hBound : 1 ≤ (k.choose r : ℝ) * ‖minor r P (fullFiniteRowSet r) t‖ ^ 2 := by
    rw [← hSum]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hMax u (Finset.mem_univ u)) 2)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard] using h
  have hChoose : (k.choose r : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.choose_le_two_pow k r
  have hPow : 1 ≤ (2 : ℝ) ^ k * ‖minor r P (fullFiniteRowSet r) t‖ ^ 2 :=
    hBound.trans (mul_le_mul_of_nonneg_right hChoose (sq_nonneg _))
  have hNorm : 0 < ‖minor r P (fullFiniteRowSet r) t‖ := by
    by_contra h
    have hZero := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    rw [hZero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] at hPow
    norm_num at hPow
  have hLog := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hPow
  rw [Real.log_one, Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' (sq_pos_of_pos hNorm).ne',
    Real.log_pow, Real.log_pow] at hLog
  norm_num only [Nat.cast_ofNat] at hLog
  have hCut : Real.exp (-(Real.log 2 / 2) * k) ≤ ‖minor r P (fullFiniteRowSet r) t‖ := by
    have h := Real.exp_le_exp.mpr (show -(Real.log 2 / 2) * k ≤ Real.log ‖minor r P (fullFiniteRowSet r) t‖ from by nlinarith)
    rwa [Real.exp_log hNorm] at h
  let e := ofFinEmbEquiv.symm (fullFiniteRowSet r)
  let c := ofFinEmbEquiv.symm t
  let ep : Equiv.Perm (Fin r) := Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
  refine ⟨c, ?_⟩
  have hPerm := norm_det_submatrix_equiv_equiv_complex ep (Equiv.refl _) (P.submatrix id c)
  exact hCut.trans_eq hPerm

theorem orthonormal_frame_has_large_coordinate_minor {w m : ℕ}
    (Q : Matrix (Fin w) (Fin m) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    ∃ c : Fin m ↪o Fin w,
      Real.exp (-(Real.log 2 / 2) * w) ≤ ‖(Q.submatrix c id).det‖ := by
  obtain ⟨c, hCut⟩ := coisometry_has_exponentially_large_column_minor Q.conjTranspose
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hQ)
  refine ⟨c, ?_⟩
  have hEq : Q.conjTranspose.submatrix id c = (Q.submatrix c id).conjTranspose := by ext i j; rfl
  rwa [hEq, Matrix.det_conjTranspose, norm_star] at hCut

end PeriodicBands
