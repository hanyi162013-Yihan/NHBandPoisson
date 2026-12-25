module

public import NHBandPoisson.PinnedWeightShortIntervalComparison
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Logarithmic padding suppresses the polynomial prefactor in the
pinned-weight comparison. -/

@[expose] public section

namespace NHBandPoisson

noncomputable def pinnedWeightPadding (D : ℝ) (W : ℕ) : ℕ :=
  1+⌈D*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊

theorem pinnedWeightPadding_pos (D : ℝ) (W : ℕ) : 0<pinnedWeightPadding D W := by
  unfold pinnedWeightPadding
  omega

theorem half_le_pinnedWeightLog {W : ℕ} (hW : 0<W) : 1/2≤Real.log (2*(W:ℝ)) := by
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  exact (show (1:ℝ)/2≤Real.log 2 by linarith [Real.log_two_gt_d9]).trans
    (Real.log_le_log (by norm_num) (by linarith))

theorem le_pinnedWeightPadding {D : ℝ} (hD : 2≤D) {W : ℕ} (hW : 0<W) :
    W≤pinnedWeightPadding D W := by
  have h := Nat.le_ceil (D*(W:ℝ)*Real.log (2*(W:ℝ)))
  have hLog := half_le_pinnedWeightLog hW
  have hDLog : 1≤D*Real.log (2*(W:ℝ)) :=
    (by norm_num : (1:ℝ)=2*(1/2)) ▸ mul_le_mul hD hLog (by norm_num) (by linarith)
  have hW' : (W:ℝ)≤D*W*Real.log (2*(W:ℝ)) := by
    calc
      _≤(W:ℝ)*(D*Real.log (2*(W:ℝ))) := le_mul_of_one_le_right (Nat.cast_nonneg _) hDLog
      _=_ := by ring
  exact (show W≤⌈D*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊ by exact_mod_cast hW'.trans h).trans (by
    unfold pinnedWeightPadding
    omega)

theorem pinnedWeightPadding_le_scale {D : ℝ} (hD : 0≤D) {W : ℕ} (hW : 0<W) :
    (pinnedWeightPadding D W:ℝ)≤(D+4)*W*Real.log (2*(W:ℝ)) := by
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hLog := half_le_pinnedWeightLog hW
  have h := Nat.ceil_lt_add_one
    (mul_nonneg (mul_nonneg hD (Nat.cast_nonneg W)) (by linarith : 0≤Real.log (2*(W:ℝ))))
  have hTwo : 2≤4*(W:ℝ)*Real.log (2*(W:ℝ)) := by nlinarith
  unfold pinnedWeightPadding
  push_cast
  linarith

theorem pinnedWeightPadding_le_quadratic {D : ℝ} (hD : 0≤D) {W : ℕ} (hW : 0<W) :
    (pinnedWeightPadding D W:ℝ)≤(2*D+2)*(W:ℝ)^2 := by
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hw' : 0<(W:ℝ) := by exact_mod_cast hW
  have hLog := half_le_pinnedWeightLog hW
  have hLog' : Real.log (2*(W:ℝ))≤2*(W:ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h := Nat.ceil_lt_add_one
    (mul_nonneg (mul_nonneg hD (Nat.cast_nonneg W)) (by linarith : 0≤Real.log (2*(W:ℝ))))
  have hMul := mul_le_mul_of_nonneg_left hLog' (mul_nonneg hD hw'.le)
  have hSq : 1≤(W:ℝ)^2 := by nlinarith
  unfold pinnedWeightPadding
  push_cast
  nlinarith only [h,hMul,hSq]

theorem paddedPinnedWeightError_logarithmic_le {A c D : ℝ}
    (hA : 0≤A) (hc : 0<c) (hD : 636≤c*D) {W : ℕ} (hW : 0<W) :
    paddedPinnedWeightError A c W (pinnedWeightPadding D W)≤A := by
  have hw : (0:ℝ)<W := by exact_mod_cast hW
  have hw₁ : (1:ℝ)≤W := by exact_mod_cast hW
  have hLogW := Real.log_nonneg hw₁
  have hLog := Real.log_le_log hw (show (W:ℝ)≤2*(W:ℝ) by linarith)
  have h₀ := Nat.le_ceil (D*(W:ℝ)*Real.log (2*(W:ℝ)))
  have h₁ := mul_le_mul_of_nonneg_left h₀ hc.le
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul hD hLog hLogW (show 0≤c*D by linarith)) hw.le
  have hPower : (W:ℝ)^636=Real.exp (Real.log (W:ℝ)*636) := by
    rw [mul_comm,show (636:ℝ)=(636:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hw]
  have hExp : Real.log (W:ℝ)*636 - c*(⌈D*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊:ℝ)/W≤0 := by
    rw [sub_nonpos,le_div_iff₀ hw]
    calc
      _≤c*(D*W*Real.log (2*(W:ℝ))) := by linarith only [h₂]
      _≤_ := h₁
  unfold paddedPinnedWeightError pinnedWeightPadding
  rw [Nat.add_sub_cancel_left, hPower, mul_assoc, ← Real.exp_add]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by simpa only [sub_eq_add_neg,neg_div,neg_mul] using hExp)) hA).trans_eq (mul_one _)

end NHBandPoisson
