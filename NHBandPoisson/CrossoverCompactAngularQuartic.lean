module

public import NHBandPoisson.CrossoverCompactAngularDevQuartic
public import NHBandPoisson.CrossoverGradedFourthPowers
public import NHBandPoisson.CrossoverTraceLogAnalyticRemainder
public import NHBandPoisson.GinibreMatrixNormComparison

/-! The local compact determinant and inverse-trace action through
degree four, with error uniform in the bulk parameter. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactAngularLogQuartic (q : ℝ) (X Y : M) : ℂ :=
  let a := ginibreAngularDevLinear X Y
  let b := ginibreAngularDevQuadratic X Y
  let c := ginibreAngularDevCubic X Y
  let d := crossoverCompactAngularDevQuartic X Y
  (1-(q:ℂ))*d.trace+((q:ℂ)-1/2)*(b^2+(a*c+c*a)).trace+
    (1/3-(q:ℂ))*(a^2*b+(a*b)*a+b*a^2).trace+((q:ℂ)-1/4)*(a^4).trace

private def separatedQuartic (q : ℝ) (a b c d : M) : ℂ :=
  (1-(q:ℂ))*(a+b+c+d).trace+((q:ℂ)-1/2)*(crossoverGradedSquare a b c).trace+
    (1/3-(q:ℂ))*(crossoverGradedCube a b).trace+((q:ℂ)-1/4)*(a^4).trace

private theorem separatedQuartic_coefficients (q : ℝ) (X Y : M) :
    separatedQuartic q (ginibreAngularDevLinear X Y) (ginibreAngularDevQuadratic X Y)
      (ginibreAngularDevCubic X Y) (crossoverCompactAngularDevQuartic X Y)=
      ginibreAngularLogLinear q X Y+ginibreAngularLogQuadratic q X Y+ginibreAngularLogCubic q X Y+
        crossoverCompactAngularLogQuartic q X Y := by
  simp only [separatedQuartic,crossoverCompactAngularLogQuartic,crossoverGradedSquare,crossoverGradedCube,
    ginibreAngularLogLinear,ginibreAngularLogQuadratic,ginibreAngularLogCubic,Matrix.trace_add]
  ring

private theorem norm_q_sub_const_le_one {q z : ℝ} (hq : 0≤q) (hq' : q≤1) (hz : 0≤z) (hz' : z≤1) :
    ‖(q:ℂ)-(z:ℂ)‖≤1 := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr (by constructor <;> linarith only [hq,hq',hz,hz'])

theorem norm_crossoverCompactLogCoefficients_le_one {q : ℝ} (hq : 0≤q) (hq' : q≤1) :
    ‖1-(q:ℂ)‖≤1 ∧ ‖(q:ℂ)-1/2‖≤1 ∧ ‖1/3-(q:ℂ)‖≤1 ∧ ‖(q:ℂ)-1/4‖≤1 := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Complex.ofReal_one] using norm_q_sub_const_le_one zero_le_one le_rfl hq hq'
  · simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      norm_q_sub_const_le_one hq hq' (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  · simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      norm_q_sub_const_le_one (by norm_num : 0≤(1/3:ℝ)) (by norm_num) hq hq'
  · simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      norm_q_sub_const_le_one hq hq' (by norm_num : 0≤(1/4:ℝ)) (by norm_num)

private theorem norm_const_mul_trace_le {u : ℂ} (hu : ‖u‖≤1) (E : M) :
    ‖u*E.trace‖≤(k:ℝ)*‖E‖ := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (norm_trace_le_card_mul_ginibreMatrixOperatorNorm E)

private theorem norm_logQuarticInDeviation_sub_le [Nonempty (Fin k)] {q : ℝ}
    (hq : 0≤q) (hq' : q≤1) (E F : M) (hE : ‖E‖≤1) (hF : ‖F‖≤1) :
    ‖ginibreAngularLogQuarticInDeviation q E-ginibreAngularLogQuarticInDeviation q F‖≤
      10*(k:ℝ)*‖E-F‖ := by
  have hForm : ginibreAngularLogQuarticInDeviation q E-ginibreAngularLogQuarticInDeviation q F=
      (1-(q:ℂ))*(E-F).trace+((q:ℂ)-1/2)*(E^2-F^2).trace+
        (1/3-(q:ℂ))*(E^3-F^3).trace+((q:ℂ)-1/4)*(E^4-F^4).trace := by
    simp only [ginibreAngularLogQuarticInDeviation,ginibreAngularLogCubicInDeviation,Matrix.trace_sub]
    ring
  have hBound (j : ℕ) : ‖E^(j+1)-F^(j+1)‖≤((j+1:ℕ):ℝ)*‖E-F‖ := by
    simpa only [one_pow,mul_one] using norm_crossoverNoncommPow_sub_pow_le hE hF j
  obtain ⟨hC₁,hC₂,hC₃,hC₄⟩ := norm_crossoverCompactLogCoefficients_le_one hq hq'
  have h₁ := norm_const_mul_trace_le hC₁ (E-F)
  have h₂ := (norm_const_mul_trace_le hC₂ (E^2-F^2)).trans
    (mul_le_mul_of_nonneg_left (hBound 1) (Nat.cast_nonneg k))
  have h₃ := (norm_const_mul_trace_le hC₃ (E^3-F^3)).trans
    (mul_le_mul_of_nonneg_left (hBound 2) (Nat.cast_nonneg k))
  have h₄ := (norm_const_mul_trace_le hC₄ (E^4-F^4)).trans
    (mul_le_mul_of_nonneg_left (hBound 3) (Nat.cast_nonneg k))
  rw [hForm]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans_eq ?_)
  push_cast
  ring

private theorem norm_logQuarticInDeviation_sub_separated_le [Nonempty (Fin k)] {q r : ℝ}
    (hq : 0≤q) (hq' : q≤1) (hr : 0≤r) (hr₁ : r≤1) (a b c d : M)
    (ha : ‖a‖≤r) (hb : ‖b‖≤r^2) (hc : ‖c‖≤r^3) (hd : ‖d‖≤r^4) :
    ‖ginibreAngularLogQuarticInDeviation q (a+b+c+d)-separatedQuartic q a b c d‖≤838*(k:ℝ)*r^5 := by
  let s := a+b+c+d
  have he : ginibreAngularLogQuarticInDeviation q s-separatedQuartic q a b c d=
      ((q:ℂ)-1/2)*(s^2-crossoverGradedSquare a b c).trace+
        (1/3-(q:ℂ))*(s^3-crossoverGradedCube a b).trace+((q:ℂ)-1/4)*(s^4-a^4).trace := by
    simp only [ginibreAngularLogQuarticInDeviation,ginibreAngularLogCubicInDeviation,separatedQuartic,s,Matrix.trace_sub]
    ring
  change ‖ginibreAngularLogQuarticInDeviation q s-separatedQuartic q a b c d‖≤_
  rw [he]
  obtain ⟨hSq,hCu,hFo⟩ := norm_crossoverGradedFourthPowers_sub_le hr hr₁ ha hb hc hd
  obtain ⟨_,hC₂,hC₃,hC₄⟩ := norm_crossoverCompactLogCoefficients_le_one hq hq'
  have h₁ := (norm_const_mul_trace_le hC₂
    (s^2-crossoverGradedSquare a b c)).trans (mul_le_mul_of_nonneg_left hSq (Nat.cast_nonneg k))
  have h₂ := (norm_const_mul_trace_le hC₃
    (s^3-crossoverGradedCube a b)).trans (mul_le_mul_of_nonneg_left hCu (Nat.cast_nonneg k))
  have h₃ := (norm_const_mul_trace_le hC₄
    (s^4-a^4)).trans (mul_le_mul_of_nonneg_left hFo (Nat.cast_nonneg k))
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

private theorem norm_compactAction_sub_logQuarticInDeviation_le {a d A : ℝ} (Z : M)
    (hLog : a≤d → ∀ q : ℝ, 0≤q → q≤1 →
      ‖crossoverComplexDeviationAction q Z-ginibreAngularLogQuarticInDeviation q Z‖≤4*(k:ℝ)^6*a^5)
    (hNonneg : 0≤a) (hZ : a≤A) (hAd : A≤d) {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    ‖crossoverComplexDeviationAction q Z-ginibreAngularLogQuarticInDeviation q Z‖≤4*(k:ℝ)^6*A^5 :=
  (hLog (hZ.trans hAd) q hq.1 hq.2).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hNonneg hZ 5) (by positivity))

set_option maxHeartbeats 7000000 in
theorem exists_norm_crossoverCompactAngularAction_sub_quartic_le (hk : 0<k) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ X Y : M,∀ {r q : ℝ},q∈Icc (0:ℝ) 1 →
      ‖X‖≤r → ‖Y‖≤r → r≤δ →
      ‖crossoverComplexDeviationAction q (ginibreAngularExponentialDeviation X Y)-
        (ginibreAngularLogLinear q X Y+ginibreAngularLogQuadratic q X Y+
          ginibreAngularLogCubic q X Y+crossoverCompactAngularLogQuartic q X Y)‖≤C*r^5 := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨d,hd,hLog⟩ := exists_norm_ginibreAngularLog_sub_quarticInDeviation_le (k:=k)
  let D := 4+Real.exp 1
  let δ := min (1/4) (min 1 d/D)
  have hD : 0<D := by unfold D; positivity
  refine ⟨4*(k:ℝ)^6*D^5+10*(k:ℝ)*Real.exp 1+838*(k:ℝ),δ,by positivity,
    lt_min (by norm_num) (div_pos (lt_min zero_lt_one hd) hD),?_⟩
  intro X Y r q hq hX hY hr
  let a := ginibreAngularDevLinear X Y
  let b := ginibreAngularDevQuadratic X Y
  let c := ginibreAngularDevCubic X Y
  let e := crossoverCompactAngularDevQuartic X Y
  let s := a+b+c+e
  let Z := ginibreAngularExponentialDeviation X Y
  let U := crossoverComplexDeviationAction q Z
  let V := ginibreAngularLogQuarticInDeviation q Z
  let R := ginibreAngularLogQuarticInDeviation q s
  let P := separatedQuartic q a b c e
  have hr₀ : 0≤r := (norm_nonneg X).trans hX
  have hr₁ : r≤1 := (hr.trans (min_le_left _ _)).trans (by norm_num)
  obtain ⟨ha,hb,hc⟩ := norm_ginibreAngularDeviation_coefficients_le hk X Y hr₀ hX hY
  have he : ‖e‖≤r^4 := norm_crossoverCompactAngularDevQuartic_le X Y hX hY
  have hs : ‖s‖≤4*r := by
    have hPow {j : ℕ} (hj : 1≤j) : r^j≤r := by
      simpa only [pow_one] using (pow_le_pow_of_le_one hr₀ hr₁ hj)
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ha (hb.trans (hPow (by decide : 1≤2)))))
        (hc.trans (hPow (by decide : 1≤3))))) (he.trans (hPow (by decide : 1≤4)))).trans_eq (by ring))
  have hErr : ‖Z-s‖≤Real.exp 1*r^5 := norm_crossoverCompactAngularDeviation_sub_quartic_le hk X Y hr₁ hX hY
  have hZ : ‖Z‖≤D*r := by
    have hPow : r^5≤r := by simpa only [pow_one] using pow_le_pow_of_le_one hr₀ hr₁ (by decide : 1≤5)
    exact (norm_le_norm_sub_add _ s).trans ((add_le_add
      (hErr.trans (mul_le_mul_of_nonneg_left hPow (Real.exp_nonneg _))) hs).trans_eq (by unfold D; ring))
  have hSmall : D*r≤min 1 d := by
    have hh := (le_div_iff₀ hD).mp (hr.trans (min_le_right _ _))
    simpa only [mul_comm] using hh
  have hZ₁ : ‖Z‖≤1 := hZ.trans (hSmall.trans (min_le_left _ _))
  have hs₁ : ‖s‖≤1 := hs.trans (by linarith only [hr.trans (min_le_left _ _)])
  have h₁' : ‖U-V‖≤4*(k:ℝ)^6*D^5*r^5 := by
    rw [show 4*(k:ℝ)^6*D^5*r^5=4*(k:ℝ)^6*(D*r)^5 by rw [mul_pow,mul_assoc]]
    have hNonneg : 0≤@norm M Matrix.normedAddCommGroup.toNorm Z := by
      exact @norm_nonneg M Matrix.normedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup Z
    have hZent : @norm M Matrix.normedAddCommGroup.toNorm Z≤D*r :=
      (norm_le_ginibreMatrixOperatorNorm Z).trans hZ
    exact norm_compactAction_sub_logQuarticInDeviation_le Z (hLog Z) hNonneg hZent
      (hSmall.trans (min_le_right _ _)) hq
  have h₂ : ‖V-R‖≤(10*(k:ℝ))*(Real.exp 1*r^5) :=
    (norm_logQuarticInDeviation_sub_le hq.1 hq.2 Z s hZ₁ hs₁).trans
      (mul_le_mul_of_nonneg_left hErr (by positivity))
  have h₃ : ‖R-P‖≤838*(k:ℝ)*r^5 :=
    norm_logQuarticInDeviation_sub_separated_le hq.1 hq.2 hr₀ hr₁ a b c e ha hb hc he
  rw [← separatedQuartic_coefficients q X Y]
  change ‖U-P‖≤_
  calc
    ‖U-P‖ ≤ ‖U-V‖+‖V-P‖ := norm_sub_le_norm_sub_add_norm_sub U V P
    _ ≤ ‖U-V‖+(‖V-R‖+‖R-P‖) := add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub V R P)
    _ ≤ 4*(k:ℝ)^6*D^5*r^5+((10*(k:ℝ))*(Real.exp 1*r^5)+838*(k:ℝ)*r^5) :=
      add_le_add h₁' (add_le_add h₂ h₃)
    _ = _ := by ring

end NHBandPoisson
