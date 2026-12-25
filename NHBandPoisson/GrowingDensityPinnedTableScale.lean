module

public import NHBandPoisson.GrowingDensityPinnedWindowCostCalibration
public import NHBandPoisson.GrowingDensityTableExponentAbsorption

/-! Match the actual finite comparison exponents to those in the
growing-width argument using the path and window lengths. -/

@[expose] public noncomputable section

namespace NHBandPoisson

private theorem growingDensity_log_add_one_le_two_log {w : ℝ} (hw : 2≤w) :
    Real.log (w+1)≤2*Real.log w := by
  have h : w+1≤w^2 := by nlinarith only [hw,sq_nonneg (w-2)]
  have h' := Real.log_le_log (by positivity : 0<w+1) h
  rw [Real.log_pow] at h'
  norm_num at h'
  exact h'

theorem growingDensityPinnedFixedSignComparisonExponent_le_scale {W n : ℕ}
    (hW : 2≤W) (δ D M : ℝ) (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (hM : 0≤M)
    (hLog : 1≤Real.log (W:ℝ))
    (hPath : ((n+1:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ)) :
    growingDensityPinnedFixedSignComparisonExponent W n δ D ≤
      (M*(11+5*D+Real.log (54/δ)+10)+2*Real.log 3)*((W:ℝ)*Real.log (W:ℝ)^2) := by
  let w : ℝ := W
  let l := Real.log w
  let c := 11+5*D+Real.log (54/δ)
  have hw₂ : 2≤w := by unfold w; exact_mod_cast hW
  have hc : 0≤c := by
    have h : 1≤54/δ := (le_div_iff₀ hδ).mpr (by linarith)
    unfold c
    linarith [Real.log_nonneg h]
  have hcl : c≤c*l := le_mul_of_one_le_right hc hLog
  have hB : 11+5*D+5*Real.log (w+1)+Real.log (54/δ)≤(c+10)*l := by
    nlinarith only [hcl,growingDensity_log_add_one_le_two_log hw₂]
  have hB₀ : 0≤11+5*D+5*Real.log (w+1)+Real.log (54/δ) := by
    have h := Real.log_nonneg (show 1≤w+1 by linarith)
    linarith only [hc,h]
  have h1 := mul_le_mul hPath hB hB₀ (show 0≤M*w*l by positivity)
  have hLSq : 1≤l^2 := one_le_pow₀ hLog
  have hEnd : 2*w*Real.log 3≤2*w*Real.log 3*l^2 :=
    le_mul_of_one_le_right (by positivity : 0≤2*w*Real.log 3) hLSq
  unfold growingDensityPinnedFixedSignComparisonExponent
  push_cast at h1 ⊢
  change ((n:ℝ)+1)*(11+5*D+5*Real.log (w+1)+Real.log (54/δ))+w*2*Real.log 3 ≤ _
  change (M*(c+10)+2*Real.log 3)*(w*l^2) ≥ _
  nlinarith only [h1,hEnd]

theorem growingDensityPinnedWindowComparisonExponent_le_scale {W n : ℕ}
    (hW : 2≤W) (q δ D M K : ℝ) (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ)
    (hD : 0≤D) (hM : 0≤M) (hK : 0≤K) (hδW : 2≤δ*(W:ℝ))
    (hLog : 1≤Real.log (W:ℝ)) (R : Finset (Fin (n+1))) (η : ℕ)
    (hRows : (R.card:ℝ)≤M*(W:ℝ)^((1:ℝ)/2)) (hη : (η:ℝ)≤K*(W:ℝ)^((7:ℝ)/8)) :
    growingDensityPinnedWindowComparisonExponent W q δ D R η ≤
      (M*(11+5*D+Real.log 9+10)+(2*M+1)*Real.log (8/δ)) *
          ((W:ℝ)^((1:ℝ)/2)*Real.log (W:ℝ)) +
        (36*(2*K+3)^2/δ)*(W:ℝ)^((3:ℝ)/4) := by
  let w : ℝ := W
  let l := Real.log w
  let p := w^((1:ℝ)/2)
  let f := w^((7:ℝ)/8)
  let g := w^((3:ℝ)/4)
  let a := W-kernelBalancedLevel W q-1
  let c := 11+5*D+Real.log 9
  have hw₂ : 2≤w := by unfold w; exact_mod_cast hW
  have hw : 0<w := by linarith
  have hp : 1≤p := Real.one_le_rpow (by linarith : 1≤w) (by norm_num)
  have hf : 1≤f := Real.one_le_rpow (by linarith : 1≤w) (by norm_num)
  have hc : 0≤c := by unfold c; positivity
  have hl : 0≤l := hLog.trans' zero_le_one
  have hcl : c≤c*l := le_mul_of_one_le_right hc hLog
  have hB : 11+5*D+Real.log 9+5*Real.log (w+1)≤(c+10)*l := by
    nlinarith only [hcl,growingDensity_log_add_one_le_two_log hw₂]
  have hB₀ : 0≤11+5*D+Real.log 9+5*Real.log (w+1) := by
    have h := Real.log_nonneg (show 1≤w+1 by linarith)
    linarith only [hc,h]
  have h1 := mul_le_mul hRows hB hB₀ (show 0≤M*p by positivity)
  have hLogδ : 0≤Real.log (8/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have h2a : 2*(R.card:ℝ)+1≤(2*M+1)*p := by
    linarith only [hRows,hp]
  have h2b : (2*M+1)*p≤(2*M+1)*p*l :=
    le_mul_of_one_le_right (by positivity) hLog
  have h2 := mul_le_mul_of_nonneg_right (h2a.trans h2b) hLogδ
  have hW₀ : 0<W := by omega
  have ha₀ := kernelBalancedUnforced_ge hW₀ hq hδ hq'
  have haNat : 1≤W-kernelBalancedLevel W q := by
    exact_mod_cast (show (1:ℝ)≤((W-kernelBalancedLevel W q:ℕ):ℝ) by linarith only [hδW,ha₀])
  have ha : δ*w/2≤(a:ℝ) := by
    unfold a
    rw [Nat.cast_sub haNat,Nat.cast_one]
    linarith only [hδW,ha₀]
  have hDen : 0<δ*w/2 := by positivity
  have hη' : 2*(η:ℝ)+3≤(2*K+3)*f := by
    linarith only [hη,hf]
  have hPow : f^2=g*w := by
    unfold f g
    rw [← Real.rpow_natCast,← Real.rpow_mul hw.le]
    conv_rhs => arg 2; rw [← Real.rpow_one w]
    rw [← Real.rpow_add hw]
    norm_num
  have h3 : 18*(2*(η:ℝ)+3)^2/(a:ℝ)≤(36*(2*K+3)^2/δ)*g := by
    calc
      _ ≤ 18*((2*K+3)*f)^2/(δ*w/2) := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hη' _) (by norm_num)) hDen ha
      _ = _ := by rw [mul_pow,hPow]; field_simp [hδ.ne',hw.ne']; ring
  unfold growingDensityPinnedWindowComparisonExponent
  push_cast
  change (R.card:ℝ)*(11+5*D+Real.log 9+5*Real.log (w+1))+
    ((2:ℝ)*(R.card:ℝ)+1)*Real.log (8/δ)+18*(2*(η:ℝ)+3)^2/(a:ℝ) ≤ _
  change _ ≤ (M*(c+10)+(2*M+1)*Real.log (8/δ))*(p*l)+(36*(2*K+3)^2/δ)*g
  nlinarith only [h1,h2,h3]

theorem growingDensity_badBuffer_power_le_scale {w K : ℝ} (hw : 0<w)
    (hLarge : 32*Real.log 8≤w^((3:ℝ)/4)) {m : ℕ} (hm : K*w^((1:ℝ)/2)≤(m:ℝ)) :
    (8*Real.exp (-w*(w^(-(1:ℝ)/8))^2/16))^m ≤
      Real.exp (-(K/32)*w^((5:ℝ)/4)) := by
  have hScale : w*(w^(-(1:ℝ)/8))^2=w^((3:ℝ)/4) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hw.le]
    conv_lhs => arg 1; rw [← Real.rpow_one w]
    rw [← Real.rpow_add hw]
    norm_num
  have hScale' : w^((1:ℝ)/2)*w^((3:ℝ)/4)=w^((5:ℝ)/4) := by
    rw [← Real.rpow_add hw]
    norm_num
  rw [show -w*(w^(-(1:ℝ)/8))^2/16=-(w*(w^(-(1:ℝ)/8))^2)/16 by ring,hScale,
    ← Real.exp_log (by norm_num : (0:ℝ)<8),← Real.exp_add,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hStep : Real.log 8 + -w^((3:ℝ)/4)/16≤-w^((3:ℝ)/4)/32 := by linarith only [hLarge]
  calc
    _ ≤ (m:ℝ)*(-w^((3:ℝ)/4)/32) := mul_le_mul_of_nonneg_left hStep (Nat.cast_nonneg m)
    _ ≤ (K*w^((1:ℝ)/2))*(-w^((3:ℝ)/4)/32) :=
      mul_le_mul_of_nonpos_right hm (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
    _ = -(K/32)*(w^((1:ℝ)/2)*w^((3:ℝ)/4)) := by ring
    _ = _ := by rw [hScale']

end NHBandPoisson
