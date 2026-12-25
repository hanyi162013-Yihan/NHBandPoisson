module

public import PeriodicBands.OmittedSparseNormal

/-! # The explicit least-singular cutoff dominates a fixed polynomial

For deformation norm at most w^A, exponent 2*A+8 suffices once w is
large enough in terms of the fixed positive scalar/projection constants.
-/

@[expose] public section
noncomputable section
open Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def sparseNormalPolynomialConstant (a : ℝ) : ℝ := a / (8 * (2 + a))

theorem sparse_normal_polynomial_lower {a : ℝ} (ha : 0 < a) (A : ℕ)
    {w : ℕ} (hw : 0 < w) :
    sparseNormalPolynomialConstant a / (w : ℝ) ^ (A + 3) ≤
      sparseNormalScale w (a / (2 * Real.sqrt w)) ((w : ℝ) ^ A + (w : ℝ) ^ 2) := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hRoot : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwR
  have hRootOne : (1 : ℝ) ≤ Real.sqrt (w : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hwOne
  let γ := a / (2 * Real.sqrt (w : ℝ))
  let H := (w : ℝ) ^ A + (w : ℝ) ^ 2 + γ
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hγUpper : γ ≤ a := by
    dsimp only [γ]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (w : ℝ))).mpr
    nlinarith
  have hPowA : (w : ℝ) ^ A ≤ (w : ℝ) ^ (A + 2) := pow_le_pow_right₀ hwOne (by omega)
  have hPowTwo : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ (A + 2) := pow_le_pow_right₀ hwOne (by omega)
  have hPowOne : (1 : ℝ) ≤ (w : ℝ) ^ (A + 2) := one_le_pow₀ hwOne
  have hHUpper : H ≤ (2 + a) * (w : ℝ) ^ (A + 2) := by
    dsimp only [H]
    nlinarith [mul_le_mul_of_nonneg_left hPowOne ha.le]
  have hScale : sparseNormalScale w γ ((w : ℝ) ^ A + (w : ℝ) ^ 2) = a / (8 * w * H) := by
    unfold sparseNormalScale
    dsimp only [γ, H]
    field_simp [hRoot.ne']
    nlinarith [Real.sq_sqrt hwR.le]
  rw [hScale]
  have hDen := mul_le_mul_of_nonneg_left hHUpper (by positivity : (0 : ℝ) ≤ 8 * w)
  have hRatio := div_le_div_of_nonneg_left ha.le (by positivity : (0 : ℝ) < 8 * w * H) hDen
  apply le_trans _ hRatio
  unfold sparseNormalPolynomialConstant
  have hExp : A + 3 = A + 2 + 1 := by omega
  rw [hExp, pow_succ]
  apply le_of_eq
  field_simp
  <;> ring

def leastSingularPolynomialConstant (a c : ℝ) : ℝ :=
  min (a / 4) (c * sparseNormalPolynomialConstant a ^ 2)

theorem leastSingularPolynomialConstant_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < leastSingularPolynomialConstant a c := by
  unfold leastSingularPolynomialConstant sparseNormalPolynomialConstant
  positivity

theorem least_singular_explicit_polynomial_lower {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (A : ℕ)
    {w : ℕ} (hw : 0 < w) :
    leastSingularPolynomialConstant a c / (w : ℝ) ^ (2 * A + 7) ≤
      min ((a / (2 * Real.sqrt w)) / 2)
        (sparseNormalScale w (a / (2 * Real.sqrt w)) ((w : ℝ) ^ A + (w : ℝ) ^ 2) *
          (c * sparseNormalScale w (a / (2 * Real.sqrt w)) ((w : ℝ) ^ A + (w : ℝ) ^ 2) / Real.sqrt w)) := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hRoot : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwR
  have hRootLe : Real.sqrt (w : ℝ) ≤ w := (Real.sqrt_le_iff).mpr ⟨hwR.le, by nlinarith⟩
  let b := sparseNormalPolynomialConstant a
  let β := sparseNormalScale w (a / (2 * Real.sqrt w)) ((w : ℝ) ^ A + (w : ℝ) ^ 2)
  have hb : 0 < b := by dsimp only [b, sparseNormalPolynomialConstant]; positivity
  have hβ := sparse_normal_polynomial_lower ha A hw
  have hβ0 : 0 ≤ β := (div_pos hb (pow_pos hwR _)).le.trans hβ
  have hPow : (w : ℝ) ≤ (w : ℝ) ^ (2 * A + 7) := by
    simpa only [pow_one] using pow_le_pow_right₀ hwOne (by omega : 1 ≤ 2 * A + 7)
  apply le_min
  · calc
      _ ≤ (a / 4) / (w : ℝ) ^ (2 * A + 7) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (pow_nonneg hwR.le _)
      _ ≤ (a / 4) / w := div_le_div_of_nonneg_left (by positivity) hwR hPow
      _ ≤ (a / 4) / Real.sqrt w := div_le_div_of_nonneg_left (by positivity) hRoot hRootLe
      _ = _ := by ring
  · have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ b / (w : ℝ) ^ (A + 3)) hβ 2
    have hNum := mul_le_mul_of_nonneg_left hSq hc.le
    have hMain : (c * (b / (w : ℝ) ^ (A + 3)) ^ 2) / w ≤ c * β ^ 2 / Real.sqrt w :=
      (div_le_div_of_nonneg_right hNum hwR.le).trans
        (div_le_div_of_nonneg_left (by positivity) hRoot hRootLe)
    have hIdentity : c * b ^ 2 / (w : ℝ) ^ (2 * A + 7) =
        (c * (b / (w : ℝ) ^ (A + 3)) ^ 2) / w := by
      rw [div_pow, ← pow_mul]
      have hExp : 2 * A + 7 = (A + 3) * 2 + 1 := by omega
      rw [hExp, pow_succ]
      field_simp [hwR.ne']
      <;> ring
    calc
      _ ≤ c * b ^ 2 / (w : ℝ) ^ (2 * A + 7) :=
        div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg hwR.le _)
      _ = _ := hIdentity
      _ ≤ _ := hMain
      _ = _ := by ring

theorem least_singular_polynomial_cutoff_eventually {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (A : ℕ) :
    ∀ᶠ w : ℕ in atTop, 1 / (w : ℝ) ^ (2 * A + 8) ≤
      min ((a / (2 * Real.sqrt w)) / 2)
        (sparseNormalScale w (a / (2 * Real.sqrt w)) ((w : ℝ) ^ A + (w : ℝ) ^ 2) *
          (c * sparseNormalScale w (a / (2 * Real.sqrt w)) ((w : ℝ) ^ A + (w : ℝ) ^ 2) / Real.sqrt w)) := by
  have hK := leastSingularPolynomialConstant_pos ha hc
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / leastSingularPolynomialConstant a c)
  filter_upwards [eventually_ge_atTop (max N 1)] with w hw
  have hwPos : 0 < w := by omega
  have hwR : (0 : ℝ) < w := by exact_mod_cast hwPos
  have hWidth : 1 / leastSingularPolynomialConstant a c ≤ w :=
    hN.trans (by exact_mod_cast (show N ≤ w by omega))
  have hCoeff : 1 / (w : ℝ) ≤ leastSingularPolynomialConstant a c := by
    apply (div_le_iff₀ hwR).mpr
    have h := (div_le_iff₀ hK).mp hWidth
    nlinarith
  apply le_trans _ (least_singular_explicit_polynomial_lower ha hc A hwPos)
  have hExp : 2 * A + 8 = (2 * A + 7) + 1 := by omega
  rw [hExp, pow_succ]
  calc
    1 / ((w : ℝ) ^ (2 * A + 7) * w) = (1 / (w : ℝ)) / (w : ℝ) ^ (2 * A + 7) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hCoeff (pow_nonneg hwR.le _)

end PeriodicBands
