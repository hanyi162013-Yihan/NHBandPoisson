module

public import NHBandPoisson.PoissonSwitchBlockingScale
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Trimming each macroscopic interval by a square-root buffer
separates its localization disks. The missing length and the
normalized clipping error both vanish as the scale grows. -/

@[expose] public noncomputable section

open Filter Function Metric
open scoped Topology

namespace NHBandPoisson

def poissonSwitchTrimStart (a r : ℝ) : ℝ := a*r+Real.sqrt r+2

def poissonSwitchTrimUnits (a b r : ℝ) : ℕ := ⌊(b-a)*r-2*(Real.sqrt r+2)⌋₊

theorem poissonSwitchTrimUnits_cast_le {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    (poissonSwitchTrimUnits a b r:ℝ) ≤ (b-a)*r := by
  let y := (b-a)*r-2*(Real.sqrt r+2)
  by_cases hy : 0 ≤ y
  · exact (Nat.floor_le hy).trans (sub_le_self _ (by positivity))
  · have h : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr ((lt_of_not_ge hy).trans zero_lt_one)
    change (⌊y⌋₊:ℝ) ≤ _
    rw [h,Nat.cast_zero]
    exact mul_nonneg (sub_nonneg.mpr hab) hr

theorem poissonSwitchTrimStart_add_lt_end {a b r : ℝ} (k : Fin (poissonSwitchTrimUnits a b r)) :
    poissonSwitchTrimStart a r+(k.val:ℝ) < b*r-(Real.sqrt r+2) := by
  let y := (b-a)*r-2*(Real.sqrt r+2)
  have hY : 0 ≤ y := by
    by_contra! hy
    have hZero := Nat.floor_eq_zero.mpr (hy.trans zero_lt_one)
    have hN : 0 < ⌊y⌋₊ := Nat.zero_le _ |>.trans_lt k.isLt
    exact hN.ne' hZero
  have hK : (k.val:ℝ) < (poissonSwitchTrimUnits a b r:ℝ) := by exact_mod_cast k.isLt
  have hN : (poissonSwitchTrimUnits a b r:ℝ) ≤ y := Nat.floor_le hY
  dsimp [poissonSwitchTrimStart,y] at *
  linarith

theorem poissonSwitchTrimDisk_distance_ge {a b c d r : ℝ} (h : b ≤ c) (hr : 0 ≤ r)
    (k : Fin (poissonSwitchTrimUnits a b r)) (l : Fin (poissonSwitchTrimUnits c d r)) :
    2*(Real.sqrt r+2) ≤ dist (poissonSwitchTrimStart a r+(k.val:ℝ))
      (poissonSwitchTrimStart c r+(l.val:ℝ)) := by
  have hK := poissonSwitchTrimStart_add_lt_end k
  have hL : c*r+(Real.sqrt r+2) ≤ poissonSwitchTrimStart c r+(l.val:ℝ) := by
    unfold poissonSwitchTrimStart
    linarith [Nat.cast_nonneg (α:=ℝ) l.val]
  have hR := mul_le_mul_of_nonneg_right h hr
  rw [Real.dist_eq,abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  linarith

theorem tendsto_sqrt_add_const_div_self (d : ℝ) :
    Tendsto (fun r : ℝ ↦ (Real.sqrt r+d)/r) atTop (𝓝 0) := by
  have hInv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (hInv.comp Real.tendsto_sqrt_atTop).add (hInv.const_mul d)
  simp only [mul_zero,add_zero,Function.comp_apply] at h
  apply h.congr
  intro r
  rw [add_div,Real.sqrt_div_self,div_eq_mul_inv]

theorem eventually_poissonSwitchTrim_bounds {a b : ℝ} (hab : a < b) :
    ∀ᶠ r : ℝ in atTop, a*r ≤ poissonSwitchTrimStart a r ∧
      poissonSwitchTrimStart a r+(poissonSwitchTrimUnits a b r:ℝ) ≤ b*r ∧
      b*r-(poissonSwitchTrimStart a r+(poissonSwitchTrimUnits a b r:ℝ)) ≤ Real.sqrt r+3 := by
  have h := (tendsto_sqrt_add_const_div_self 2).const_mul 2
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually (Iio_mem_nhds (sub_pos.mpr hab))] with r hr hm
  let y := (b-a)*r-2*(Real.sqrt r+2)
  have hY : 0 ≤ y := by
    change (2:ℝ)*((Real.sqrt r+2)/r) < b-a at hm
    rw [← mul_div_assoc,div_lt_iff₀ hr] at hm
    exact sub_nonneg.mpr hm.le
  have h₀ : (poissonSwitchTrimUnits a b r:ℝ) ≤ y := Nat.floor_le hY
  have h₁ : y < (poissonSwitchTrimUnits a b r:ℝ)+1 := Nat.lt_floor_add_one y
  dsimp [poissonSwitchTrimStart,y] at *
  have hR := Real.sqrt_nonneg r
  exact ⟨by linarith,by linarith,by linarith⟩

theorem tendsto_poissonSwitchTrim_clippedError {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun r : ℝ ↦ r*(C*Real.exp (-(⌊Real.sqrt r⌋₊:ℝ)/64)+
      (⌊Real.sqrt r⌋₊:ℝ)^2*Real.exp (-(Real.pi*(Real.sqrt r)^2)))) atTop (𝓝 0) := by
  let U (x : ℝ) := (C*Real.exp (1/64))*(x^2*Real.exp (-x/64))+x^4*Real.exp (-x/64)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_div_neg 2).const_mul (C*Real.exp (1/64))).add
      (tendsto_pow_mul_exp_div_neg 4)
    simpa only [U,mul_zero,add_zero] using h
  apply squeeze_zero' _ _ (hU.comp Real.tendsto_sqrt_atTop)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    let x := Real.sqrt r
    let k := ⌊x⌋₊
    have hx : 1 ≤ x := by
      have h := Real.sqrt_le_sqrt hr
      simpa only [Real.sqrt_one] using h
    have hx₀ : 0 ≤ x := zero_le_one.trans hx
    have hX : x^2 = r := Real.sq_sqrt (zero_le_one.trans hr)
    have hK : (k:ℝ) ≤ x := Nat.floor_le hx₀
    have hK' : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
    have hClip : Real.exp (-(k:ℝ)/64) ≤ Real.exp (1/64)*Real.exp (-x/64) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hDisk : Real.exp (-(Real.pi*x^2)) ≤ Real.exp (-x/64) := by
      apply Real.exp_le_exp.mpr
      have hXX : x ≤ x^2 := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx)]
      have hPi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hL := mul_le_mul_of_nonneg_right hPi (sq_nonneg x)
      linarith
    change r*(C*Real.exp (-(k:ℝ)/64)+(k:ℝ)^2*Real.exp (-(Real.pi*x^2))) ≤ U x
    rw [← hX]
    calc
      _ ≤ x^2*(C*(Real.exp (1/64)*Real.exp (-x/64))+x^2*Real.exp (-x/64)) := by gcongr
      _ = _ := by unfold U; ring

end NHBandPoisson
