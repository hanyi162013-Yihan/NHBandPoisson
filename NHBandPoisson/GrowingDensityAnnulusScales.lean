module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The annulus width from v64 balances differentiation of the disk
expansion against local variation at the reference ring size. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def growingDensityAnnulusWidth (W : ℕ) : ℝ := (W:ℝ)^(-(81/80:ℝ))

theorem tendsto_growingDensityAnnulusWidth_zero : Tendsto growingDensityAnnulusWidth atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<81/80)).comp tendsto_natCast_atTop_atTop

theorem growingDensityAnnulus_error_bound {W : ℕ} (hW : 0<W) {x A B : ℝ}
    (hx : x≤1) (hA : 0≤A) (hB : 0≤B) :
    let s := growingDensityAnnulusWidth W
    B/W+A*((1+x/s)*(W:ℝ)^(-(41/40:ℝ))+2*(W:ℝ)⁻¹^5/s^2)≤
      (B+4*A)*(W:ℝ)^(-(1/80:ℝ)) := by
  intro s
  let w := (W:ℝ)
  let p := w^(-(1/80:ℝ))
  have hw₀ : 0<w := by unfold w; positivity
  have hw₁ : 1≤w := by unfold w; exact_mod_cast Nat.succ_le_iff.mpr hW
  have hs : 0<s := Real.rpow_pos_of_pos hw₀ _
  have hB' : B/w≤B*p := by
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw₁ (by norm_num)) hB
  have hFirst : (1+x/s)*w^(-(41/40:ℝ))≤2*p := by
    rw [add_mul,one_mul]
    have hPow : w^(-(41/40:ℝ))≤p := Real.rpow_le_rpow_of_exponent_le hw₁ (by norm_num)
    have hEq : (1/s)*w^(-(41/40:ℝ))=p := by
      change (1/w^(-(81/80:ℝ)))*w^(-(41/40:ℝ))=p
      rw [one_div,← Real.rpow_neg hw₀.le,← Real.rpow_add hw₀]
      norm_num [p]
    have hT : x/s*w^(-(41/40:ℝ))≤p := by
      rw [← hEq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx hs.le) (Real.rpow_nonneg hw₀.le _)
    linarith
  have hSecond : 2*w⁻¹^5/s^2≤2*p := by
    have hPow : w⁻¹^5=w^(-(5:ℝ)) := by
      rw [Real.rpow_neg hw₀.le,show (5:ℝ)=((5:ℕ):ℝ) from rfl,Real.rpow_natCast,inv_pow]
    have hSquare : s^2=w^(-(81/40:ℝ)) := by
      change (w^(-(81/80:ℝ)))^2=_
      rw [← Real.rpow_natCast,← Real.rpow_mul hw₀.le]
      norm_num
    rw [hPow,hSquare,mul_div_assoc,← Real.rpow_sub hw₀]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw₁ (by norm_num)) (by norm_num)
  calc
    _ ≤ B*p+A*(2*p+2*p) := add_le_add hB' (mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond) hA)
    _ = _ := by change _=(B+4*A)*p; ring

theorem eventually_growingDensityAnnulusWidth_mul_sqrt_size_le
    (L : ℕ→ℕ) {A : ℝ} (hA : 0<A)
    (hL : ∀ᶠ W : ℕ in atTop, (L W:ℝ)≤A*((W:ℝ)*Real.log (2*(W:ℝ)))) :
    ∀ᶠ W : ℕ in atTop, growingDensityAnnulusWidth W*Real.sqrt ((W*L W:ℕ):ℝ)≤
      (Real.sqrt A*Real.sqrt ((2:ℝ)^(3/200:ℝ)))*(W:ℝ)^(-(1/200:ℝ)) := by
  let a : ℝ := (3/200:ℝ)
  have hAt : Tendsto (fun W : ℕ ↦ 2*(W:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have hLog := hAt.eventually ((isLittleO_log_rpow_atTop (show 0<a by norm_num [a])).bound
    (show (0:ℝ)<1 by norm_num))
  filter_upwards [hLog,hL,eventually_ge_atTop 1] with W hLog hSize hW
  let w := (W:ℝ)
  have hw₁ : 1≤w := by unfold w; exact_mod_cast hW
  have hw : 0<w := zero_lt_one.trans_le hw₁
  let l := Real.log (2*w)
  have hl : 0≤l := Real.log_nonneg (by linarith)
  have hLog' : l≤(2*w)^a := by
    change ‖l‖≤1*‖(2*w)^a‖ at hLog
    have hNonneg : 0≤(2*w)^a := Real.rpow_nonneg (by positivity) _
    rwa [Real.norm_of_nonneg hl,Real.norm_of_nonneg hNonneg,one_mul] at hLog
  have hSz : (((W*L W:ℕ):ℝ))≤A*w^2*l := by
    rw [Nat.cast_mul]
    calc
      w*(L W:ℝ) ≤ w*(A*(w*l)) := mul_le_mul_of_nonneg_left hSize hw.le
      _ = _ := by ring
  have hs : growingDensityAnnulusWidth W = w^(-(81/80:ℝ)) := rfl
  have hLogS : Real.sqrt l≤Real.sqrt ((2:ℝ)^a)*w^(a/2) := by
    refine (Real.sqrt_le_sqrt hLog').trans_eq ?_
    rw [Real.mul_rpow (by positivity : (0:ℝ)≤2) hw.le,Real.sqrt_mul (Real.rpow_nonneg (by norm_num) _),
      Real.sqrt_eq_rpow (w^a),← Real.rpow_mul hw.le]
    norm_num [div_eq_mul_inv]
  have hFac : w^(-(81/80:ℝ))*w*w^(a/2)=w^(-(1/200:ℝ)) := by
    calc
      _ = w^(-(81/80:ℝ))*w^(1:ℝ)*w^(a/2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hw,← Real.rpow_add hw]; norm_num [a]
  calc
    _ ≤ growingDensityAnnulusWidth W*Real.sqrt (A*w^2*l) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSz) (Real.rpow_nonneg hw.le _)
    _ = growingDensityAnnulusWidth W*(Real.sqrt A*w*Real.sqrt l) := by
      rw [Real.sqrt_mul (by positivity : 0≤A*w^2),Real.sqrt_mul hA.le,Real.sqrt_sq hw.le]
    _ ≤ growingDensityAnnulusWidth W*(Real.sqrt A*w*(Real.sqrt ((2:ℝ)^a)*w^(a/2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogS (by positivity)) (Real.rpow_nonneg hw.le _)
    _ = _ := by rw [hs,show w^(-(81/80:ℝ))*(Real.sqrt A*w*(Real.sqrt ((2:ℝ)^a)*w^(a/2)))=
        (Real.sqrt A*Real.sqrt ((2:ℝ)^a))*(w^(-(81/80:ℝ))*w*w^(a/2)) by ring,hFac]

end NHBandPoisson
