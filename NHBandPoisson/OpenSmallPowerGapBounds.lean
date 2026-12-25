module

public import NHBandPoisson.FractionalMomentMonotonicity
public import NHBandPoisson.OpenEndpointSpatialDecay

/-! Bounds for the retained diagonals and joining bonds that are powers
of fixed constants as the fractional exponent tends to zero. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W : ℕ}

noncomputable def openSmallPowerDiagonalBound (W : ℕ) (p : ℝ) : ℝ≥0∞ :=
  (gaussianDiagonalInverseBound W W (3/4))^(p/(3/4 : ℝ))

noncomputable def openSmallPowerBondBound (W : ℕ) (p : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (2*(W : ℝ)))^(p/(3/4 : ℝ))

noncomputable def openSmallPowerGapBase (W : ℕ) : ℝ≥0∞ :=
  (gaussianDiagonalInverseBound W W (3/4)*ENNReal.ofReal (2*(W : ℝ))^2)^(1/(3/4 : ℝ))

theorem openSmallPowerGapBase_rpow (W : ℕ) {p : ℝ} (hp : 0<p) :
    (openSmallPowerGapBase W)^p =
      openSmallPowerDiagonalBound W p*openSmallPowerBondBound W p*openSmallPowerBondBound W p := by
  unfold openSmallPowerGapBase openSmallPowerDiagonalBound openSmallPowerBondBound
  rw [← ENNReal.rpow_mul,show 1/(3/4:ℝ)*p=p/(3/4:ℝ) by ring,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),pow_two,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),mul_assoc]

theorem lintegral_denseDiagonalInverseBlock_le_smallPower (hW : 0<W)
    (M : Matrix (Fin W) (Fin W) ℂ) {p : ℝ} (hp : 0<p) (hp' : p≤3/4) :
    (∫⁻ A, squareMassPower p (M+extractBlock A 0 0)⁻¹ ∂denseBoxLaw W W 1)≤
      openSmallPowerDiagonalBound W p := by
  let F (A : BandMatrix W 1) := (M+extractBlock A 0 0)⁻¹
  have hF : Measurable F := measurable_complexMatrixInverse.comp
    ((measurable_extractBlock W (0 : Fin 1) 0).const_add M)
  refine (lintegral_squareMassPower_le_largerPower _ F hF hp hp').trans ?_
  exact ENNReal.rpow_le_rpow (lintegral_denseDiagonalInverseBlock_le hW M (by norm_num) (by norm_num))
    (by positivity)

theorem lintegral_denseJoiningBond_le_smallPower (hW : 0<W) {p : ℝ} (hp : 0<p) (hp' : p≤3/4) :
    (∫⁻ A, squareMassPower p A ∂denseBoxLaw W W 1)≤openSmallPowerBondBound W p := by
  refine (lintegral_squareMassPower_le_largerPower _ id measurable_id hp hp').trans ?_
  exact ENNReal.rpow_le_rpow (lintegral_denseJoiningBond_le hW (by norm_num) (by norm_num)) (by positivity)

theorem openEndpointMoment_le_emptyGapLayout (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) (d : ℕ) :
    openEndpointMoment W (d+1) (by omega) z p≤
      gaussianDiagonalInverseBound W W p*(gaussianDiagonalInverseBound W W p*ENNReal.ofReal (2*(W : ℝ)))^d := by
  by_cases hd : d=0
  · subst d
    simpa only [zero_add,pow_zero,mul_one] using openEndpointMoment_one_le hW z hp hp'
  · have h := openEndpointMoment_le_regularLayout 0 (d-1) 0 hW z hp hp'
    have he : (d-1)*(0+1)+(0+1)+1=d+1 := by simp; omega
    rw [openEndpointMoment_congr_length W he _ (by omega) z p] at h
    have hPow (x : ℝ≥0∞) : x^(d-1)*x=x^d := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤d)]
    simpa only [openGapMomentBound,dite_eq_right (by decide : ¬0<(0:ℕ)),mul_assoc,hPow] using h

theorem openEndpointMoment_lt_top (hW : 0<W) (z : ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) (d : ℕ) :
    openEndpointMoment W (d+1) (by omega) z p<⊤ := by
  refine (openEndpointMoment_le_emptyGapLayout hW z hp hp' d).trans_lt ?_
  have hK : gaussianDiagonalInverseBound W W p<⊤ :=
    ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top hK (ENNReal.pow_lt_top (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top))

end NHBandPoisson
