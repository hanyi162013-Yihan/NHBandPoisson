module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt

/-! The Gaussian tilt in the mixed-source determinant removes the
linear term in the spectral displacement. -/

@[expose] public noncomputable section

open Complex
open scoped ComplexConjugate

namespace NHBandPoisson

theorem crossover_testEnergy_sub_pinEnergy (a u : ℂ) (t : ℝ) :
    ‖a+(t:ℂ)*u‖^2-‖a‖^2=2*t*(conj a*u).re+t^2*‖u‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem crossover_mixedSourceGaussian_exponent (a u : ℂ) {N : ℝ} (hN : 0<N) :
    N*(‖a+((Real.sqrt N)⁻¹:ℝ)*u‖^2-‖a‖^2)-
      2*Real.sqrt N*(conj a*u).re=‖u‖^2 := by
  let s := Real.sqrt N
  have hs : 0<s := Real.sqrt_pos.2 hN
  have hs2 : s^2=N := Real.sq_sqrt hN.le
  change N*(‖a+((s⁻¹:ℝ):ℂ)*u‖^2-‖a‖^2)-2*s*(conj a*u).re=_
  rw [crossover_testEnergy_sub_pinEnergy,← hs2]
  field_simp
  ring

/-- The ordinary radial exponential and the Palm tilt leave precisely
the critical Gaussian factor at every finite matrix size. -/
theorem crossover_mixedSourceGaussian_mul_tilt (a u : ℂ) {N : ℝ} (hN : 0<N) :
    Real.exp (N*(‖a+((Real.sqrt N)⁻¹:ℝ)*u‖^2-‖a‖^2))*
      ‖Complex.exp ((-(Real.sqrt N:ℂ)*conj a)*u)‖^2=Real.exp (‖u‖^2) := by
  rw [Complex.norm_exp,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  have hRe : ((-(Real.sqrt N:ℂ)*conj a)*u).re=-Real.sqrt N*(conj a*u).re := by
    rw [mul_assoc,neg_mul,Complex.neg_re,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,neg_mul]
  rw [hRe]
  have h := crossover_mixedSourceGaussian_exponent a u hN
  linarith

theorem crossover_testEnergy_gap_le (a u : ℂ) {t R : ℝ}
    (ht : 0≤t) (hR : ‖u‖≤R) :
    |‖a+(t:ℂ)*u‖^2-‖a‖^2|≤2*t*‖a‖*R+t^2*R^2 := by
  rw [crossover_testEnergy_sub_pinEnergy]
  have hCross : |(conj a*u).re|≤‖a‖*R := calc
    _ ≤ ‖conj a*u‖ := Complex.abs_re_le_norm _
    _ = ‖a‖*‖u‖ := by rw [Complex.norm_mul,Complex.norm_conj]
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*t),
    abs_of_nonneg (show 0≤t^2*‖u‖^2 from mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hRsq : ‖u‖^2≤R^2 := pow_le_pow_left₀ (norm_nonneg _) hR _
  calc
    _ ≤ (2*t)*(‖a‖*R)+t^2*R^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hCross (by positivity))
        (mul_le_mul_of_nonneg_left hRsq (sq_nonneg _))
    _ = _ := by ring

theorem crossover_microscopic_scale {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    L*(Real.sqrt (L*W))⁻¹=Real.sqrt (L/W) := by
  rw [Real.sqrt_mul hL.le,Real.sqrt_div hL.le]
  have hs : 0<Real.sqrt L := Real.sqrt_pos.mpr hL
  have hw : 0<Real.sqrt W := Real.sqrt_pos.mpr hW
  field_simp
  nlinarith only [Real.sq_sqrt hL.le]

theorem crossover_mixedSource_testEnergy_scaled_gap_le {L W : ℝ}
    (hL : 0<L) (hW : 0<W) (a u : ℂ) {R : ℝ} (hR : ‖u‖≤R) :
    let ε := (Real.sqrt (L*W))⁻¹
    L*|‖a+(ε:ℂ)*u‖^2-‖a‖^2|≤
      2*‖a‖*Real.sqrt (L/W)*R+R^2/W := by
  intro ε
  have hε : 0≤ε := by unfold ε; positivity
  have hScale : L*ε=Real.sqrt (L/W) := crossover_microscopic_scale hL hW
  have hSq : L*ε^2=W⁻¹ := by
    unfold ε
    rw [inv_pow,Real.sq_sqrt (mul_nonneg hL.le hW.le)]
    field_simp
  refine (mul_le_mul_of_nonneg_left (crossover_testEnergy_gap_le a u hε hR) hL.le).trans_eq ?_
  calc
    _ = 2*‖a‖*(L*ε)*R+(L*ε^2)*R^2 := by ring
    _ = _ := by rw [hScale,hSq,div_eq_mul_inv (R^2),mul_comm W⁻¹ (R^2)]

/-- The uniform two-parameter envelope gives the coefficient one in
front of the squared displacement, with a linear cost in the radius. -/
theorem crossover_mixedSource_tilted_envelope {L W B T A C R F : ℝ}
    (hL : 0<L) (hW : 0<W) (hB : 0≤B) (hT : 0≤T) (hA : 0≤A) (hC : 0≤C)
    (a u : ℂ) (ha : ‖a‖≤B) (hu : ‖u‖≤R)
    (hAspect : Real.sqrt (L/W)≤T) (hWidth : R^2/W≤1) :
    let ε := (Real.sqrt (L*W))⁻¹
    F≤A*Real.exp (L*W*(‖a+(ε:ℂ)*u‖^2-‖a‖^2))*
      Real.exp (C*(L*|‖a+(ε:ℂ)*u‖^2-‖a‖^2|+L*ε*‖u‖)) →
    Real.exp (-‖u‖^2)*‖Complex.exp ((-(Real.sqrt (L*W):ℂ)*conj a)*u)‖^2*F≤
      A*Real.exp C*Real.exp ((C*(2*B+1)*T)*R) := by
  intro ε hF
  let q := ‖a+(ε:ℂ)*u‖^2-‖a‖^2
  let t := ‖Complex.exp ((-(Real.sqrt (L*W):ℂ)*conj a)*u)‖^2
  have hShift : Real.exp ((L*W)*q)*t=Real.exp (‖u‖^2) :=
    crossover_mixedSourceGaussian_mul_tilt a u (mul_pos hL hW)
  have hScale : L*ε=Real.sqrt (L/W) := crossover_microscopic_scale hL hW
  have hR : 0≤R := (norm_nonneg _).trans hu
  have hGap := crossover_mixedSource_testEnergy_scaled_gap_le hL hW a u hu
  have hTotal : L*|q|+L*ε*‖u‖≤1+(2*B+1)*T*R := by
    have hG : L*|q|≤2*B*T*R+1 := hGap.trans
      (add_le_add (by gcongr) hWidth)
    have hU : L*ε*‖u‖≤T*R := by
      rw [hScale]
      exact mul_le_mul hAspect hu (norm_nonneg _) hT
    linarith only [hG,hU]
  have hCancel : Real.exp (-‖u‖^2)*Real.exp (‖u‖^2)=1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ ≤ (Real.exp (-‖u‖^2)*t)*
        (A*Real.exp ((L*W)*q)*Real.exp (C*(L*|q|+L*ε*‖u‖))) :=
      mul_le_mul_of_nonneg_left hF (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    _ = A*Real.exp (C*(L*|q|+L*ε*‖u‖)) := by
      calc
        _ = A*(Real.exp (-‖u‖^2)*(Real.exp ((L*W)*q)*t))*Real.exp (C*(L*|q|+L*ε*‖u‖)) := by ring
        _ = _ := by rw [hShift,hCancel,mul_one]
    _ ≤ A*Real.exp (C*(1+(2*B+1)*T*R)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTotal hC)) hA
    _ = _ := by
      rw [show C*(1+(2*B+1)*T*R)=C+(C*(2*B+1)*T)*R by ring,Real.exp_add]
      simp only [mul_assoc]

end NHBandPoisson
