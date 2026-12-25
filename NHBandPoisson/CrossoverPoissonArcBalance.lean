module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The choice of the number of arcs in Section 20.3 balances the
rim, multiple-hit, and intensity errors. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def crossoverPoissonEndpointRate (T : ℝ) : ℝ :=
  T*((Real.log T/T^2)^(1/3:ℝ))^2

theorem crossoverPoissonEndpointRate_eq {T : ℝ} (hT : 1<T) :
    crossoverPoissonEndpointRate T=T^(-(1/3):ℝ)*(Real.log T)^(2/3:ℝ) := by
  have hT₀ : 0<T := zero_lt_one.trans hT
  have hLog : 0<Real.log T := Real.log_pos hT
  unfold crossoverPoissonEndpointRate
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),
    show (1/3:ℝ)*((2:ℕ):ℝ)=2/3 by norm_num,Real.div_rpow hLog.le (by positivity)]
  rw [← Real.rpow_natCast T 2,← Real.rpow_mul hT₀.le,
    show ((2:ℕ):ℝ)*(2/3)=4/3 by norm_num]
  have hExp : T^(4/3:ℝ)=T*T^(1/3:ℝ) := by
    rw [show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add hT₀,Real.rpow_one]
  rw [hExp,Real.rpow_neg hT₀.le]
  field_simp

theorem tendsto_crossoverPoissonEndpointRate :
    Tendsto crossoverPoissonEndpointRate atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2/3) (show (0:ℝ)<1/3 by norm_num)).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  rw [crossoverPoissonEndpointRate_eq hT,Real.rpow_neg (by linarith : 0≤T),div_eq_mul_inv,mul_comm]

theorem crossoverPoissonArcBalance {T A : ℝ} (hT : 3≤T) (hA : 0≤A) :
    let b := (Real.log T/T^2)^(1/3:ℝ)
    let q := ⌈1/b⌉₊
    let d := 1/(q:ℝ)
    let a := A*Real.log T/T
    0<q ∧ (q:ℝ)*a+d+T*d^2+T⁻¹≤(2*A+3)*crossoverPoissonEndpointRate T := by
  intro b q d a
  have hT₀ : 0<T := by linarith only [hT]
  have hT₁ : 1≤T := by linarith only [hT]
  have hL : 1≤Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans hT)
  have hL₀ : 0<Real.log T := zero_lt_one.trans_le hL
  have hL₁ : Real.log T≤T^2 := by
    have h := Real.log_le_sub_one_of_pos hT₀
    nlinarith only [h,hT₁,sq_nonneg (T-1)]
  have hb : 0<b := by unfold b; positivity
  have hb₁ : b≤1 := Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr hL₁) (by norm_num)
  have hb₃ : b^3=Real.log T/T^2 := by
    unfold b
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),
      show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  have hQ₀ : 1/b≤(q:ℝ) := Nat.le_ceil _
  have hQ₁ : (q:ℝ)≤2/b := by
    have h := Nat.ceil_lt_add_one (by positivity : 0≤1/b)
    have hInv : 1≤1/b := (le_div_iff₀ hb).mpr (by simpa only [one_mul] using hb₁)
    linarith only [h,hInv,show 2/b=2*(1/b) by ring]
  have hQ : 0<q := by exact_mod_cast (show (0:ℝ)<q from (div_pos zero_lt_one hb).trans_le hQ₀)
  have hQ' : 0<(q:ℝ) := by exact_mod_cast hQ
  have hd : d≤b := by
    unfold d
    exact (div_le_iff₀ hQ').mpr (by
      have h := mul_le_mul_of_nonneg_right hQ₀ hb.le
      rwa [div_mul_cancel₀ _ hb.ne',mul_comm] at h)
  have ha₀ : 0≤a := by unfold a; positivity
  have hRem : (q:ℝ)*a≤2*A*(T*b^2) := by
    refine (mul_le_mul_of_nonneg_right hQ₁ ha₀).trans_eq ?_
    have hL' : Real.log T=b^3*T^2 := (eq_div_iff (by positivity)).mp hb₃ |>.symm
    unfold a
    rw [hL']
    field_simp
  have hTb : 1≤T*b := by
    apply (pow_le_pow_iff_left₀ (by norm_num : 0≤(1:ℝ)) (by positivity) (by decide : (3:ℕ)≠0)).mp
    rw [one_pow,mul_pow,hb₃,← mul_div_assoc]
    have he : T^3*Real.log T/T^2=T*Real.log T := by field_simp
    rw [he]
    exact one_le_mul_of_one_le_of_one_le hT₁ hL
  have hd' : d≤T*b^2 := hd.trans (by
    have h := mul_le_mul_of_nonneg_right hTb hb.le
    nlinarith only [h])
  have hTdd : T*d^2≤T*b^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold d; positivity) hd _) hT₀.le
  have hEnd : T⁻¹≤T*b^2 := by
    rw [← one_div]
    apply (div_le_iff₀ hT₀).mpr
    have h := pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) hTb 2
    rw [one_pow] at h
    convert h using 1 <;> ring
  refine ⟨hQ,?_⟩
  change (q:ℝ)*a+d+T*d^2+T⁻¹≤(2*A+3)*(T*b^2)
  linarith only [hRem,hd',hTdd,hEnd]

theorem crossoverPoissonArcChoice_card_le {T : ℝ} (hT : 3≤T) :
    let q := ⌈1/((Real.log T/T^2)^(1/3:ℝ))⌉₊
    (q:ℝ)≤2*T := by
  intro q
  let b := (Real.log T/T^2)^(1/3:ℝ)
  have hT₀ : 0<T := by linarith
  have hL : 1≤Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans hT)
  have hb : 0<b := by unfold b; positivity
  have hb₃ : b^3=Real.log T/T^2 := by
    unfold b
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),
      show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  have hTb : 1≤T*b := by
    apply (pow_le_pow_iff_left₀ (by norm_num : 0≤(1:ℝ)) (by positivity) (by decide : (3:ℕ)≠0)).mp
    rw [one_pow,mul_pow,hb₃,← mul_div_assoc]
    have he : T^3*Real.log T/T^2=T*Real.log T := by field_simp
    rw [he]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hL
  have hInv : 1/b≤T := (div_le_iff₀ hb).mpr hTb
  have hceil : (q:ℝ)<1/b+1 := Nat.ceil_lt_add_one (by positivity)
  linarith

end NHBandPoisson
