module

public import NHBandPoisson.CrossoverScalarQuarticSubstitution
public import NHBandPoisson.CrossoverScalarQuarticGaussian
public import NHBandPoisson.CrossoverScalarPositiveCubic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A uniform fifth-order remainder for the positive and compact
scalar actions follows from the same complex scalar expansion. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

private theorem norm_exp_sub_crossoverQuartic_le {u : ℂ} {r : ℝ} (hr : r≤1) (hu : ‖u‖≤r) :
    ‖Complex.exp u-(1+u+u^2/2+u^3/6+u^4/24)‖ ≤ 3*r^5 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp u 5
  have he : (∑ j ∈ Finset.range 5, u^j/(j.factorial:ℂ))=1+u+u^2/2+u^3/6+u^4/24 := by
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [he] at h
  exact h.trans ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _)
    ((Real.exp_le_exp.mpr (hu.trans hr)).trans Real.exp_one_lt_three.le)
    (Real.exp_nonneg _) (pow_nonneg ((norm_nonneg _).trans hu) 5)).trans_eq (mul_comm _ _))

private theorem norm_exp_sub_one_crossover_le {u : ℂ} {r : ℝ} (hr : r≤1) (hu : ‖u‖≤r) :
    ‖Complex.exp u-1‖≤3*r := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp u 1
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero,pow_one,Nat.factorial_zero,Nat.cast_one,div_one] at h
  exact h.trans ((mul_le_mul hu ((Real.exp_le_exp.mpr (hu.trans hr)).trans Real.exp_one_lt_three.le)
    (Real.exp_nonneg _) ((norm_nonneg _).trans hu)).trans_eq (mul_comm _ _))

def crossoverScalarExpCoefficient (u v : ℂ) (j : ℕ) : ℂ := (u^j+v^j)/(3*(j.factorial:ℂ))

theorem norm_crossoverScalarExpCoefficient_le {u v : ℂ} {r : ℝ}
    (hr : 0≤r) (hu : ‖u‖≤r) (hv : ‖v‖≤r) (j : ℕ) :
    ‖crossoverScalarExpCoefficient u v j‖≤r^j := by
  unfold crossoverScalarExpCoefficient
  rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast]
  have hj : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hU := (norm_add_le (u^j) (v^j)).trans (add_le_add
    ((norm_pow_le u j).trans (pow_le_pow_left₀ (norm_nonneg _) hu j))
    ((norm_pow_le v j).trans (pow_le_pow_left₀ (norm_nonneg _) hv j)))
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hU,mul_le_mul_of_nonneg_left hj (pow_nonneg hr j),pow_nonneg hr j]

theorem norm_crossoverScalarComplexAction_sub_quartic_le
    {q r : ℝ} (hq : 0≤q) (hq₁ : q≤1) (hr : 0≤r) (hr₁ : r≤1/4)
    {u v : ℂ} (hu : ‖u‖≤r) (hv : ‖v‖≤r) :
    let T := (Complex.exp u+1+Complex.exp v)/3
    let a := crossoverScalarExpCoefficient u v 1
    let b := crossoverScalarExpCoefficient u v 2
    let c := crossoverScalarExpCoefficient u v 3
    let d := crossoverScalarExpCoefficient u v 4
    ‖Complex.log T+(q:ℂ)*(T⁻¹-1)-crossoverScalarSeparatedQuartic q a b c d‖≤1000*r^5 := by
  intro T a b c d
  let s := a+b+c+d
  let Z := T-1
  have hr' : r≤1 := hr₁.trans (by norm_num)
  have ha := norm_crossoverScalarExpCoefficient_le hr hu hv 1
  have hb := norm_crossoverScalarExpCoefficient_le hr hu hv 2
  have hc := norm_crossoverScalarExpCoefficient_le hr hu hv 3
  have hd := norm_crossoverScalarExpCoefficient_le hr hu hv 4
  change ‖a‖≤r^1 at ha
  change ‖b‖≤r^2 at hb
  change ‖c‖≤r^3 at hc
  change ‖d‖≤r^4 at hd
  rw [pow_one] at ha
  have hZ : ‖Z‖≤2*r := by
    have he : Z=((Complex.exp u-1)+(Complex.exp v-1))/3 := by unfold Z T; ring
    rw [he,norm_div,Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    refine (norm_add_le _ _).trans ((add_le_add (norm_exp_sub_one_crossover_le hr' hu)
      (norm_exp_sub_one_crossover_le hr' hv)).trans_eq ?_)
    ring
  have hZ₁ : ‖Z‖≤1/2 := hZ.trans (by linarith only [hr₁])
  have hs : ‖s‖≤1 := by
    have hb' := hb.trans ((pow_le_pow_of_le_one hr hr' (by decide : 1≤2)).trans_eq (pow_one _))
    have hc' := hc.trans ((pow_le_pow_of_le_one hr hr' (by decide : 1≤3)).trans_eq (pow_one _))
    have hd' := hd.trans ((pow_le_pow_of_le_one hr hr' (by decide : 1≤4)).trans_eq (pow_one _))
    unfold s
    have h : ‖a+b+c+d‖≤‖a‖+‖b‖+‖c‖+‖d‖ := (norm_add_le (a+b+c) d).trans
      ((add_le_add (norm_add_le (a+b) c) le_rfl).trans (add_le_add (add_le_add (norm_add_le a b) le_rfl) le_rfl))
    linarith only [h,ha,hb',hc',hd',hr₁]
  have hRem : ‖Z-s‖≤2*r^5 := by
    let U := Complex.exp u-(1+u+u^2/2+u^3/6+u^4/24)
    let V := Complex.exp v-(1+v+v^2/2+v^3/6+v^4/24)
    have he : Z-s=(U+V)/3 := by
      unfold Z T s a b c d U V crossoverScalarExpCoefficient
      norm_num [Nat.factorial]
      ring
    rw [he,norm_div,Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    exact (norm_add_le _ _).trans ((add_le_add (norm_exp_sub_crossoverQuartic_le hr' hu)
      (norm_exp_sub_crossoverQuartic_le hr' hv)).trans_eq (by ring))
  let X := Complex.log T+(q:ℂ)*(T⁻¹-1)
  let Y := crossoverScalarDeviationQuartic q Z
  let Y' := crossoverScalarDeviationQuartic q s
  let P := crossoverScalarSeparatedQuartic q a b c d
  have h₁ : ‖X-Y‖≤96*r^5 := by
    have h := norm_crossoverScalarDeviationQuartic_error_le hq hq₁ hZ₁
    rw [show (1:ℂ)+Z=T by unfold Z; ring] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZ _) (by norm_num)).trans_eq
      (by ring))
  have h₂ : ‖Y-Y'‖≤20*r^5 := by
    have h := norm_crossoverScalarDeviationQuartic_sub_le hq hq₁ (hZ₁.trans (by norm_num)) hs
    exact h.trans ((mul_le_mul_of_nonneg_left hRem (by norm_num)).trans_eq (by ring))
  have h₃ : ‖Y'-P‖≤838*r^5 := norm_crossoverScalarSeparatedQuartic_error_le hq hq₁ hr hr' ha hb hc hd
  change ‖X-P‖≤_
  refine (norm_sub_le_norm_sub_add_norm_sub X Y P).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub Y Y' P).trans (add_le_add h₂ h₃))).trans ?_)
  linarith only [pow_nonneg hr 5]

theorem crossoverScalarSeparatedQuartic_action_coefficients (q p x : ℝ) (ζ : ℂ) :
    let u := ζ*(-(p:ℂ))
    let v := ζ*(x:ℂ)
    crossoverScalarSeparatedQuartic q
      (crossoverScalarExpCoefficient u v 1) (crossoverScalarExpCoefficient u v 2)
      (crossoverScalarExpCoefficient u v 3) (crossoverScalarExpCoefficient u v 4) =
        ζ*(((1-q)*(x-p)/3:ℝ):ℂ)+ζ^2*(crossoverScalarActionQuadratic q p x:ℂ)+
          ζ^3*(crossoverScalarActionCubic q p x:ℂ)+ζ^4*(crossoverScalarActionQuartic q p x:ℂ) := by
  dsimp only
  unfold crossoverScalarSeparatedQuartic crossoverScalarExpCoefficient
    crossoverScalarActionQuadratic crossoverScalarActionCubic crossoverScalarActionQuartic
  norm_num [Nat.factorial]
  push_cast
  ring

theorem abs_crossoverPositiveScalarAction_quartic_error_le {p x q r : ℝ}
    (hq : 0≤q) (hq₁ : q≤1) (hr : 0≤r) (hr₁ : r≤1/4) (hp : |p|≤r) (hx : |x|≤r) :
    |crossoverScalarFrameStepEnergy q p x-(crossoverScalarActionQuadratic q p x+
      crossoverScalarActionCubic q p x+crossoverScalarActionQuartic q p x)|≤1000*r^5 := by
  let u := (1:ℂ)*(-(p:ℂ))
  let v := (1:ℂ)*(x:ℂ)
  let T := neighborhoodRatio p x/3
  have hT : 0<T := div_pos (neighborhoodRatio_pos p x) (by norm_num)
  have hU : ‖u‖≤r := by simpa only [u,one_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs] using hp
  have hV : ‖v‖≤r := by simpa only [v,one_mul,Complex.norm_real,Real.norm_eq_abs] using hx
  have h := norm_crossoverScalarComplexAction_sub_quartic_le hq hq₁ hr hr₁ hU hV
  dsimp only at h
  have hA := crossoverScalarSeparatedQuartic_action_coefficients q p x 1
  dsimp only at hA
  change crossoverScalarSeparatedQuartic q
    (crossoverScalarExpCoefficient u v 1) (crossoverScalarExpCoefficient u v 2)
      (crossoverScalarExpCoefficient u v 3) (crossoverScalarExpCoefficient u v 4) = _ at hA
  have hT' : (Complex.exp u+1+Complex.exp v)/3=(T:ℂ) := by
    simp only [u,v,T,neighborhoodRatio,one_mul,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_exp,Complex.ofReal_neg]
    ring
  rw [hA,hT'] at h
  simp only [one_mul,one_pow] at h
  rw [← Complex.ofReal_log hT.le,← Complex.ofReal_inv,← Complex.ofReal_one,← Complex.ofReal_sub,
    ← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_add,← Complex.ofReal_add,
    ← Complex.ofReal_add,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  have he : Real.log T+q*(T⁻¹-1)=localEnergy q p x := by
    unfold localEnergy ratioEnergy T
    rw [inv_div]
  rw [he] at h
  have hE : localEnergy q p x - ((1-q)*(x-p)/3 + crossoverScalarActionQuadratic q p x +
      crossoverScalarActionCubic q p x + crossoverScalarActionQuartic q p x) =
      crossoverScalarFrameStepEnergy q p x -
        (crossoverScalarActionQuadratic q p x+crossoverScalarActionCubic q p x+crossoverScalarActionQuartic q p x) := by
    unfold crossoverScalarFrameStepEnergy
    ring
  rwa [hE] at h

theorem norm_crossoverCompactScalarAction_quartic_error_le {p x q r : ℝ}
    (hq : 0≤q) (hq₁ : q≤1) (hr : 0≤r) (hr₁ : r≤1/4) (hp : |p|≤r) (hx : |x|≤r) :
    let T := crossoverRankOneAngularFactor p x
    ‖Complex.log T+(q:ℂ)*(T⁻¹-1)-
      (Complex.I*((1-q)*(p-x)/3:ℝ)-crossoverScalarActionQuadratic q p x+
        Complex.I*(crossoverScalarActionCubic q p x:ℂ)+crossoverScalarActionQuartic q p x)‖≤1000*r^5 := by
  intro T
  let u := (-Complex.I)*(-(p:ℂ))
  let v := (-Complex.I)*(x:ℂ)
  have hU : ‖u‖≤r := by simpa only [u,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using hp
  have hV : ‖v‖≤r := by simpa only [v,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using hx
  have h := norm_crossoverScalarComplexAction_sub_quartic_le hq hq₁ hr hr₁ hU hV
  dsimp only at h
  have hA := crossoverScalarSeparatedQuartic_action_coefficients q p x (-Complex.I)
  dsimp only at hA
  change crossoverScalarSeparatedQuartic q
    (crossoverScalarExpCoefficient u v 1) (crossoverScalarExpCoefficient u v 2)
      (crossoverScalarExpCoefficient u v 3) (crossoverScalarExpCoefficient u v 4) = _ at hA
  have hT' : (Complex.exp u+1+Complex.exp v)/3=T := by
    unfold T crossoverRankOneAngularFactor u v
    rw [neg_mul_neg,mul_comm Complex.I (p:ℂ),mul_comm (-Complex.I) (x:ℂ),mul_neg,← neg_mul]
  rw [hA,hT'] at h
  have h₂ : (-Complex.I)^2 = -(1:ℂ) := by rw [neg_sq,Complex.I_sq]
  have h₃ : (-Complex.I)^3 = Complex.I := by rw [show (3:ℕ)=2+1 by decide,pow_succ,h₂]; ring
  have h₄ : (-Complex.I)^4 = (1:ℂ) := by rw [show (4:ℕ)=2*2 by decide,pow_mul,h₂]; ring
  rw [h₂,h₃,h₄,one_mul,neg_one_mul] at h
  convert h using 4
  push_cast
  ring

end NHBandPoisson
