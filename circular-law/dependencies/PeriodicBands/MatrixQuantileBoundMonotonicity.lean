module

public import PeriodicBands.SchurQuantilePowerBounds
public import PeriodicBands.SingularHilbertSchmidtQuantile

/-! # Compatible parameters for a common finite-block quantile invariant -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem matrix_zero_quantile_bound (M q₀ d : ℕ) {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) :
    MatrixQuantileBound M q₀ K H d (0 : Matrix ι κ ℂ) := by
  intro q hq₀ hqM
  simp only [matrixSingularValues, map_zero, LinearMap.singularValues_zero, Finsupp.zero_apply]
  positivity

theorem MatrixQuantileBound.mono_constant {M q₀ d : ℕ} {K K' H : ℝ} {A : Matrix ι κ ℂ}
    (hA : MatrixQuantileBound M q₀ K H d A) (hK : K ≤ K') (hH : 0 ≤ H) :
    MatrixQuantileBound M q₀ K' H d A := by
  intro q hq₀ hqM
  apply (hA q hq₀ hqM).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (pow_nonneg hH d))
    (pow_nonneg (div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg q)) d)

theorem MatrixQuantileBound.mono_scale {M q₀ d : ℕ} {K H H' : ℝ} {A : Matrix ι κ ℂ}
    (hA : MatrixQuantileBound M q₀ K H d A) (hK : 0 ≤ K) (hH : 0 ≤ H) (hHH' : H ≤ H') :
    MatrixQuantileBound M q₀ K H' d A := by
  intro q hq₀ hqM
  apply (hA q hq₀ hqM).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hHH' d) hK)
    (pow_nonneg (div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg q)) d)

theorem MatrixQuantileBound.mono_lower_index {M q₀ q₁ d : ℕ} {K H : ℝ} {A : Matrix ι κ ℂ}
    (hA : MatrixQuantileBound M q₀ K H d A) (hq : q₀ ≤ q₁) :
    MatrixQuantileBound M q₁ K H d A :=
  fun q hq₁ hqM => hA q (hq.trans hq₁) hqM

theorem MatrixQuantileBound.mono_power {M q₀ d d' : ℕ} {K H : ℝ} {A : Matrix ι κ ℂ}
    (hA : MatrixQuantileBound M q₀ K H d A) (hq₀ : 0 < q₀)
    (hK : 0 ≤ K) (hH : 1 ≤ H) (hd : d ≤ d') :
    MatrixQuantileBound M q₀ K H d' A := by
  intro q hq₀q hqM
  have hqR : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le hq₀ hq₀q)
  have hRatio : (1 : ℝ) ≤ (M : ℝ) / q := (le_div_iff₀ hqR).mpr
    (by simpa using (show (q : ℝ) ≤ M by exact_mod_cast hqM))
  apply (hA q hq₀q hqM).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH hd) hK)
    (pow_le_pow_right₀ hRatio hd) (by positivity) (by positivity)

theorem matrix_quantile_power_bound_of_energy {M q₀ d : ℕ} {K H : ℝ}
    (hq₀ : 0 < q₀) (hd : 1 ≤ d) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (A : Matrix ι κ ℂ) (hEnergy : (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ H ^ 2 * M) :
    MatrixQuantileBound M q₀ K H d A := by
  intro q hq₀q hqM
  have hq : 0 < q := lt_of_lt_of_le hq₀ hq₀q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hH0 : 0 ≤ H := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hRatio : (1 : ℝ) ≤ (M : ℝ) / q := (le_div_iff₀ hqR).mpr
    (by simpa using (show (q : ℝ) ≤ M by exact_mod_cast hqM))
  have hPowH : H ≤ H ^ d := by simpa only [pow_one] using pow_le_pow_right₀ hH hd
  have hPowRatio : (M : ℝ) / q ≤ ((M : ℝ) / q) ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ hRatio hd
  calc
    _ ≤ H * M / q := matrix_singular_hilbert_schmidt_scale A hq hqM hH0 hEnergy
    _ = H * ((M : ℝ) / q) := by rw [mul_div_assoc]
    _ ≤ (K * H ^ d) * ((M : ℝ) / q) ^ d :=
      mul_le_mul (hPowH.trans (le_mul_of_one_le_left (pow_nonneg hH0 d) hK)) hPowRatio
        (by positivity) (by positivity)

theorem schur_quantile_power_constant_ge {K : ℝ} (hK : 1 ≤ K) (d : ℕ) :
    K ≤ 5 * K ^ 5 * (26 : ℝ) ^ (5 * d) := by
  have hPow : K ≤ K ^ 5 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ 5 by omega)
  have h26 : (1 : ℝ) ≤ (26 : ℝ) ^ (5 * d) := one_le_pow₀ (by norm_num)
  have hK0 : 0 ≤ K := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h26 (show 0 ≤ K ^ 5 by positivity)]

end PeriodicBands
