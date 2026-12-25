module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-! At scale n, use n⁶ blocks of n² unit windows with buffers of
length 2n+4. The localization radius and clipping level are both n. -/

@[expose] public noncomputable section

open Filter Function
open scoped Topology

namespace NHBandPoisson

def poissonSwitchBlockingLength (n : ℕ) : ℕ := n^6*(n^2+(2*n+4))

theorem cast_poissonSwitchBlockingLength (n : ℕ) :
    (poissonSwitchBlockingLength n:ℝ) = (n:ℝ)^6*((n:ℝ)^2+(2*(n:ℝ)+4)) := by
  unfold poissonSwitchBlockingLength
  push_cast
  rfl

theorem pow_eight_le_cast_poissonSwitchBlockingLength (n : ℕ) :
    (n:ℝ)^8 ≤ (poissonSwitchBlockingLength n:ℝ) := by
  rw [cast_poissonSwitchBlockingLength]
  calc
    _ = (n:ℝ)^6*(n:ℝ)^2 := by ring
    _ ≤ _ := by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem tendsto_cast_poissonSwitchBlockingLength :
    Tendsto (fun n : ℕ ↦ (poissonSwitchBlockingLength n:ℝ)) atTop atTop :=
  tendsto_atTop_mono pow_eight_le_cast_poissonSwitchBlockingLength
    ((tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem tendsto_cast_poissonSwitchBlockingLength_div_pow :
    Tendsto (fun n : ℕ ↦ (poissonSwitchBlockingLength n:ℝ)/(n:ℝ)^8) atTop (𝓝 1) := by
  have hInv : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((hInv.const_mul 2).add ((hInv.pow 2).const_mul 4))
  simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [cast_poissonSwitchBlockingLength]
  field_simp [hnR]

theorem tendsto_pow_mul_exp_div_neg (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x^k*Real.exp (-x/64)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 64))).const_mul ((64:ℝ)^k)
  rw [mul_zero] at h
  apply h.congr
  intro x
  simp only [Function.comp_apply,id_eq,neg_div]
  rw [div_pow,← mul_assoc]
  have he : (64:ℝ)^k*(x^k/(64:ℝ)^k) = x^k := by field_simp
  rw [he]

def poissonSwitchBlockingError (C D : ℝ) (n : ℕ) : ℝ :=
  2*D*(n:ℝ)^6*(2*(n:ℝ)+4)+
    2*((n:ℝ)^6*(n:ℝ)^2)^2*(C*Real.exp (-(n:ℝ)/64)+(n:ℝ)^2*Real.exp (-(Real.pi*(n:ℝ)^2)))

theorem tendsto_poissonSwitchBlockingError_div_pow {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    Tendsto (fun n : ℕ ↦ poissonSwitchBlockingError C D n/(n:ℝ)^8) atTop (𝓝 0) := by
  let U (x : ℝ) := 4*D*x⁻¹+8*D*(x⁻¹)^2+
    2*C*(x^8*Real.exp (-x/64))+2*(x^10*Real.exp (-x/64))
  have hInv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := (((hInv.const_mul (4*D)).add ((hInv.pow 2).const_mul (8*D))).add
      ((tendsto_pow_mul_exp_div_neg 8).const_mul (2*C))).add
      ((tendsto_pow_mul_exp_div_neg 10).const_mul 2)
    simpa only [U,mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using h
  apply squeeze_zero' _ _ (hU.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  · exact Eventually.of_forall fun _ ↦ by unfold poissonSwitchBlockingError; positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let x := (n:ℝ)
    have hx : (1:ℝ) ≤ x := by
      change (1:ℝ) ≤ (n:ℝ)
      exact_mod_cast hn
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hexp : Real.exp (-(Real.pi*x^2)) ≤ Real.exp (-x/64) := by
      apply Real.exp_le_exp.mpr
      have hXX : x ≤ x^2 := by nlinarith [mul_nonneg hx₀.le (sub_nonneg.mpr hx)]
      have hPi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hL := mul_le_mul_of_nonneg_right hPi (sq_nonneg x)
      linarith
    change (2*D*x^6*(2*x+4)+2*(x^6*x^2)^2*
        (C*Real.exp (-x/64)+x^2*Real.exp (-(Real.pi*x^2))))/x^8 ≤ U x
    calc
      _ ≤ (2*D*x^6*(2*x+4)+2*(x^6*x^2)^2*
          (C*Real.exp (-x/64)+x^2*Real.exp (-x/64)))/x^8 := by gcongr
      _ = _ := by
        unfold U
        field_simp [hx₀.ne']
        ring

end NHBandPoisson
