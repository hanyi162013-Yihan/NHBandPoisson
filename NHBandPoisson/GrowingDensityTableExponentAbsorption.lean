module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The global buffer exponent of order W^(5/4) absorbs the
conditioning cost, and the local exponent of order W^(9/10) absorbs
the window and boundary-row costs. Both estimates beat all powers. -/

@[expose] public noncomputable section

open Filter Asymptotics
open scoped Topology

namespace NHBandPoisson

private theorem growingDensity_rpow_isLittleO_rpow {a b : ℝ} (hab : a<b) :
    (fun w : ℝ ↦ w^a) =o[atTop] (fun w : ℝ ↦ w^b) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw h
    exact ((Real.rpow_pos_of_pos hw b).ne' h).elim
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    rw [neg_sub,Real.rpow_sub hw]

theorem growingDensity_exp_sub_rpow_isLittleO {a : ℝ} (ha : 0<a)
    {c : ℝ} (hc : 0<c) {g : ℝ → ℝ} (hg : g =o[atTop] (fun w : ℝ ↦ w^a))
    (P p s : ℝ) :
    (fun w : ℝ ↦ P*w^p*Real.exp (g w-c*w^a)) =o[atTop] (fun w : ℝ ↦ w^s) := by
  let h (w : ℝ) := g w+p*Real.log w
  have hh : h =o[atTop] (fun w : ℝ ↦ w^a) :=
    hg.add ((isLittleO_log_rpow_atTop ha).const_mul_left p)
  have hEq : (fun w : ℝ ↦ P*w^p*Real.exp (g w-c*w^a)) =ᶠ[atTop]
      (fun w : ℝ ↦ P*Real.exp (h w-c*w^a)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    unfold h
    rw [Real.rpow_def_of_pos hw,show g w+p*Real.log w-c*w^a=(Real.log w*p)+(g w-c*w^a) by ring,
      Real.exp_add,mul_assoc]
  have hLeft : (fun w : ℝ ↦ Real.exp (h w-c*w^a)) =O[atTop]
      (fun w : ℝ ↦ Real.exp (-(c/2)*w^a)) := by
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [hh.bound (show 0<c/2 by positivity),eventually_gt_atTop (0:ℝ)] with w hw hW
    simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hUpper := (le_abs_self (h w)).trans (show |h w|≤(c/2)*w^a by
      simpa [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hW a)] using hw)
    exact Real.exp_le_exp.mpr (by linarith only [hUpper])
  have hRight : (fun w : ℝ ↦ Real.exp (-(c/2)*w^a)) =o[atTop] (fun w : ℝ ↦ w^s) := by
    have hpow := (isLittleO_exp_neg_mul_rpow_atTop (show 0<c/2 by positivity) (s/a)).comp_tendsto
      (tendsto_rpow_atTop ha)
    apply hpow.congr' EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    simp only [Function.comp_apply,← Real.rpow_mul hw.le]
    rw [mul_div_cancel₀ _ ha.ne']
  exact ((hLeft.trans_isLittleO hRight).const_mul_left P).congr' hEq.symm EventuallyEq.rfl

theorem growingDensity_global_buffer_cost_isLittleO {A c : ℝ} (hc : 0<c) (P p s : ℝ) :
    (fun w : ℝ ↦ P*w^p*Real.exp (A*(w*Real.log w^2)-c*w^((5:ℝ)/4))) =o[atTop]
      (fun w : ℝ ↦ w^s) := by
  apply growingDensity_exp_sub_rpow_isLittleO (by norm_num) hc _ P p s
  have hl : (fun w : ℝ ↦ Real.log w^2) =o[atTop] (fun w : ℝ ↦ w^((1:ℝ)/4)) := by
    simpa only [show (2:ℝ)=((2:ℕ):ℝ) from rfl,Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (s:=1/4) 2 (by norm_num)
  have h := ((isBigO_refl (fun w : ℝ ↦ w) atTop).mul_isLittleO hl).const_mul_left A
  apply h.congr' EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  change w*w^((1:ℝ)/4)=w^((5:ℝ)/4)
  conv_lhs => arg 1; rw [← Real.rpow_one w]
  rw [← Real.rpow_add hw]
  norm_num

theorem growingDensity_local_window_cost_isLittleO {A c : ℝ} (hc : 0<c) (P p s : ℝ) :
    (fun w : ℝ ↦ P*w^p*Real.exp (A*(w^((3:ℝ)/4)+w^((1:ℝ)/2)*Real.log w)-c*w^((9:ℝ)/10))) =o[atTop]
      (fun w : ℝ ↦ w^s) := by
  apply growingDensity_exp_sub_rpow_isLittleO (by norm_num) hc _ P p s
  have hA : (fun w : ℝ ↦ w^((3:ℝ)/4)) =o[atTop] (fun w : ℝ ↦ w^((9:ℝ)/10)) :=
    growingDensity_rpow_isLittleO_rpow (by norm_num)
  have hl := isLittleO_log_rpow_atTop (r:=2/5) (by norm_num)
  have h := (isBigO_refl (fun w : ℝ ↦ w^((1:ℝ)/2)) atTop).mul_isLittleO hl
  have hB : (fun w : ℝ ↦ w^((1:ℝ)/2)*Real.log w) =o[atTop] (fun w : ℝ ↦ w^((9:ℝ)/10)) := by
    apply h.congr' EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    change w^((1:ℝ)/2)*w^((2:ℝ)/5)=w^((9:ℝ)/10)
    rw [← Real.rpow_add hw]
    norm_num
  exact (hA.add hB).const_mul_left A

end NHBandPoisson
