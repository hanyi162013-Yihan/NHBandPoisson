module

public import PeriodicBands.OmittedSparseNormal

/-! # The explicit weak floor for an arbitrary deterministic deformation -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def weakFloorNormalConstant (a : ℝ) : ℝ := a / (8 * (1 + a))

def weakDeformedFloorConstant (a c : ℝ) : ℝ :=
  min (a / 4) (c * weakFloorNormalConstant a ^ 2)

theorem weak_deformed_floor_constant_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < weakDeformedFloorConstant a c := by
  unfold weakDeformedFloorConstant weakFloorNormalConstant
  positivity

theorem weak_floor_sparse_normal_lower {a U : ℝ} (ha : 0 < a) (hU : 0 ≤ U)
    {w : ℕ} (hw : 0 < w) :
    weakFloorNormalConstant a / ((w : ℝ) * (1 + U + (w : ℝ) ^ 2)) ≤
      sparseNormalScale w (a / (2 * Real.sqrt w)) (U + (w : ℝ) ^ 2) := by
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hRoot : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwR
  have hRootOne : (1 : ℝ) ≤ Real.sqrt (w : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hwOne
  let γ := a / (2 * Real.sqrt (w : ℝ))
  let H := U + (w : ℝ) ^ 2 + γ
  let T := 1 + U + (w : ℝ) ^ 2
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hT : 1 ≤ T := by dsimp only [T]; nlinarith [sq_nonneg (w : ℝ)]
  have hγUpper : γ ≤ a := by
    dsimp only [γ]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (w : ℝ))).mpr
    nlinarith
  have hHUpper : H ≤ (1 + a) * T := by
    have hMul := mul_le_mul_of_nonneg_left hT ha.le
    dsimp only [H, T] at *
    nlinarith
  have hScale : sparseNormalScale w γ (U + (w : ℝ) ^ 2) = a / (8 * w * H) := by
    unfold sparseNormalScale
    dsimp only [γ, H]
    field_simp [hRoot.ne']
    nlinarith [Real.sq_sqrt hwR.le]
  rw [hScale]
  have hDen := mul_le_mul_of_nonneg_left hHUpper (by positivity : (0 : ℝ) ≤ 8 * w)
  have hRatio := div_le_div_of_nonneg_left ha.le (by positivity : (0 : ℝ) < 8 * w * H) hDen
  apply le_trans _ hRatio
  unfold weakFloorNormalConstant
  dsimp only [T]
  apply le_of_eq
  field_simp
  <;> ring

theorem weak_deformed_floor_explicit_lower {a c U : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hU : 0 ≤ U) {w : ℕ} (hw : 0 < w) :
    weakDeformedFloorConstant a c /
        ((w : ℝ) ^ 2 * Real.sqrt w * (1 + U + (w : ℝ) ^ 2) ^ 2) ≤
      min ((a / (2 * Real.sqrt w)) / 2)
        (sparseNormalScale w (a / (2 * Real.sqrt w)) (U + (w : ℝ) ^ 2) *
          (c * sparseNormalScale w (a / (2 * Real.sqrt w)) (U + (w : ℝ) ^ 2) / Real.sqrt w)) := by
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hRoot : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwR
  let T := 1 + U + (w : ℝ) ^ 2
  let b := weakFloorNormalConstant a
  let β := sparseNormalScale w (a / (2 * Real.sqrt w)) (U + (w : ℝ) ^ 2)
  have hT : 1 ≤ T := by dsimp only [T]; nlinarith [sq_nonneg (w : ℝ)]
  have hb : 0 < b := by dsimp only [b, weakFloorNormalConstant]; positivity
  have hβ := weak_floor_sparse_normal_lower ha hU hw
  have hβNonneg : 0 ≤ β := (div_pos hb (by positivity : 0 < (w : ℝ) * T)).le.trans hβ
  have hDen : Real.sqrt (w : ℝ) ≤ (w : ℝ) ^ 2 * Real.sqrt w * T ^ 2 := by
    have hwSq : 1 ≤ (w : ℝ) ^ 2 := one_le_pow₀ hwOne
    have hTSq : 1 ≤ T ^ 2 := one_le_pow₀ hT
    have hProduct := mul_le_mul hwSq hTSq (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hProduct hRoot.le]
  apply le_min
  · calc
      _ ≤ (a / 4) / ((w : ℝ) ^ 2 * Real.sqrt w * T ^ 2) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (a / 4) / Real.sqrt w := div_le_div_of_nonneg_left (by positivity) hRoot hDen
      _ = _ := by ring
  · have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ b / ((w : ℝ) * T)) hβ 2
    have hMain := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hc.le) hRoot.le
    calc
      _ ≤ c * b ^ 2 / ((w : ℝ) ^ 2 * Real.sqrt w * T ^ 2) :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (c * (b / ((w : ℝ) * T)) ^ 2) / Real.sqrt w := by
        field_simp
        <;> ring
      _ ≤ c * β ^ 2 / Real.sqrt w := hMain
      _ = _ := by ring

end PeriodicBands
