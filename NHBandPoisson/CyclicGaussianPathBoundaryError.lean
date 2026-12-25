module

public import NHBandPoisson.QuadraticRingInterpolatedTightness
public import NHBandPoisson.FlatScoreCyclicFactor

/-! The cyclic shift error of an interpolated prefix is bounded by
the size of the increments at its two boundaries. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem sum_abs_quadraticRingCenteredPrefixWeight_sub_rotate_le (k : ℕ) (t : ℝ) :
    (∑ i : Fin (k + 1), |quadraticRingCenteredPrefixWeight (k + 1) t i -
      quadraticRingCenteredPrefixWeight (k + 1) t (finRotate (k + 1) i)|) ≤ 2 := by
  let w := quadraticRingCenteredPrefixWeight (k + 1) t
  let e := finRotate (k + 1)
  have hmono : Antitone w := by
    intro i j hij
    unfold w quadraticRingCenteredPrefixWeight quadraticRingPrefixWeight
    have h : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (show i.val ≤ j.val from hij)
    exact sub_le_sub_right (min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_left h _))) _
  have hStep (j : Fin k) : e j.castSucc = j.succ := finRotate_of_lt j.isLt
  have hTerm (j : Fin k) : |w j.castSucc - w (e j.castSucc)| = w j.castSucc - w j.succ := by
    rw [hStep, abs_of_nonneg (sub_nonneg.mpr (hmono (by exact Nat.le_succ j.val)))]
  have hLast : |w (Fin.last k) - w (e (Fin.last k))| = w 0 - w (Fin.last k) := by
    rw [show e (Fin.last k) = 0 from finRotate_last, abs_of_nonpos (sub_nonpos.mpr (hmono (Fin.zero_le _))), neg_sub]
  change (∑ i, |w i - w (e i)|) ≤ _
  rw [Fin.sum_univ_castSucc, hLast]
  simp only [hTerm, Finset.sum_sub_distrib]
  have hA := Fin.sum_univ_castSucc w
  have hB := Fin.sum_univ_succ w
  have hWidth : w 0 - w (Fin.last k) ≤ 1 := by
    have ha := quadraticRingPrefixWeight_le_one (k + 1) t (0 : Fin (k + 1))
    have hb := quadraticRingPrefixWeight_nonneg (k + 1) t (Fin.last k)
    unfold w quadraticRingCenteredPrefixWeight
    linarith only [ha, hb]
  linarith only [hA, hB, hWidth]

theorem norm_quadraticRingInterpolatedPath_rotate_sub_le (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (x : Fin (k + 1) → ℝ) :
    ‖quadraticRingInterpolatedPath (k + 1) c
      (WithLp.toLp 2 (fun i ↦ x ((finRotate (k + 1)).symm i) - x i))‖ ≤ 2 * c * ‖x‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let e := finRotate (k + 1)
  let w := quadraticRingCenteredPrefixWeight (k + 1) (t : ℝ)
  rw [quadraticRingInterpolatedPath_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
  change c * |∑ i, (x (e.symm i) - x i) * w i| ≤ _
  have he : (∑ i, x (e.symm i) * w i) = ∑ i, x i * w (e i) := by
    simpa only [Equiv.apply_symm_apply] using Equiv.sum_comp e.symm (fun i ↦ x i * w (e i))
  rw [show (∑ i, (x (e.symm i) - x i) * w i) = ∑ i, x i * (w (e i) - w i) by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, he]]
  have h : |∑ i, x i * (w (e i) - w i)| ≤ 2 * ‖x‖ := by
    calc
      _ ≤ ∑ i, |x i * (w (e i) - w i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖x‖ * |w i - w (e i)| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_sub_comm (w (e i))]
        exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) (abs_nonneg _)
      _ ≤ 2 * ‖x‖ := by
        rw [← Finset.mul_sum, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (sum_abs_quadraticRingCenteredPrefixWeight_sub_rotate_le k t) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left h hc).trans_eq (by ring)

theorem norm_cyclicInnovationMatrix_inverse_mulVec_le {ρ : ℝ} (hρ : |ρ| < 1)
    {ℓ : ℕ} (x : Fin ℓ → ℝ) :
    ‖(cyclicInnovationMatrix ρ ℓ)⁻¹ *ᵥ x‖ ≤ ‖x‖ / (1 - |ρ|) := by
  let A := cyclicInnovationMatrix ρ ℓ
  let y := A⁻¹ *ᵥ x
  have hDet := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_cyclicInnovationMatrix hρ ℓ)
  have hAx : A *ᵥ y = x := by
    unfold y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hDet, Matrix.one_mulVec]
  have h (i : Fin ℓ) : |y i| ≤ ‖x‖ + |ρ| * ‖y‖ := by
    have he := congrFun hAx i
    rw [show (A *ᵥ y) i = y i - ρ * y ((finRotate ℓ).symm i) from cyclicInnovationMatrix_mulVec ρ y i] at he
    rw [show y i = x i + ρ * y ((finRotate ℓ).symm i) by linarith only [he]]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    simp_rw [← Real.norm_eq_abs]
    exact add_le_add (norm_le_pi_norm x i)
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm y _) (norm_nonneg _))
  have hY : ‖y‖ ≤ ‖x‖ + |ρ| * ‖y‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun i ↦ by rw [Real.norm_eq_abs]; exact h i
  exact (le_div_iff₀ (sub_pos.mpr hρ)).mpr (by nlinarith only [hY])

end NHBandPoisson
