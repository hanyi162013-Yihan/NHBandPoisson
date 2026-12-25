module

public import NHBandPoisson.CrossoverArcShortArcSeries
public import NHBandPoisson.CrossoverArcCircleHeatRegularity

/-! A uniform short-time estimate for the interval moment. Only positivity,
periodicity and normalization of the circle kernel enter the bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology NNReal

namespace NHBandPoisson

theorem crossoverArcShortArcSecondMoment_zeroTime_error {K : ℝ→ℝ} (hK : Continuous K)
    (h₀ : ∀ x,0≤K x) (hP : Function.Periodic K 1) (hM : (∫ x in (0:ℝ)..1,K x)=1)
    (d : unitInterval) {T y Y : ℝ} (hT : 0≤T) (hy : 0≤y) (hY : y≤Y) :
    0≤crossoverArcShortArcSecondMoment K T d y-(d:ℝ)*Real.exp (d*y) ∧
    crossoverArcShortArcSecondMoment K T d y-(d:ℝ)*Real.exp (d*y) ≤
      Real.exp Y*(Real.exp (T*Y/6)-1) := by
  let a := crossoverArcShortArcCoefficient K d
  let Z := ∑' m,(T*y)^m*a m
  have hd := d.property.1
  have hd₁ := d.property.2
  have hA := crossoverArcShortArcCoefficient_bounds hK h₀ hP hM hd hd₁
  obtain ⟨hS,hU⟩ := crossoverArc_shortArcSeries_le_exp hd (mul_nonneg hT hy) (fun m ↦ (hA m).1) (fun m ↦ (hA m).2)
  have hL : (d:ℝ)≤Z := by
    simpa [Z,a,crossoverArcShortArcCoefficient] using hS.le_tsum 0
      (fun m _ ↦ mul_nonneg (pow_nonneg (mul_nonneg hT hy) _) (hA m).1)
  change 0≤Real.exp (d*y)*Z-(d:ℝ)*Real.exp (d*y) ∧ _
  have hdY : (d:ℝ)*y≤Y := (mul_le_of_le_one_left hy hd₁).trans hY
  have hF : (d:ℝ)*Real.exp (d*y)≤Real.exp Y :=
    (mul_le_of_le_one_left (Real.exp_nonneg _) hd₁).trans (Real.exp_le_exp.mpr hdY)
  have hdSq : (d:ℝ)^2≤1 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hArg : T*y*(d:ℝ)^2/6≤T*Y/6 := by
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg hT hy) hdSq).trans
      (mul_le_mul_of_nonneg_left hY hT)) (by norm_num)
  have hExp := Real.exp_le_exp.mpr hArg
  have hE : 0≤Real.exp (T*Y/6)-1 := sub_nonneg.mpr (Real.one_le_exp (by have := hy.trans hY; positivity))
  refine ⟨by nlinarith [mul_nonneg (Real.exp_nonneg (d*y)) (sub_nonneg.mpr hL)],?_⟩
  change Real.exp (d*y)*Z-(d:ℝ)*Real.exp (d*y)≤_
  calc
    _ ≤ Real.exp (d*y)*((d:ℝ)*Real.exp (T*Y/6))-(d:ℝ)*Real.exp (d*y) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left (hU.trans (mul_le_mul_of_nonneg_left hExp hd))
        (Real.exp_nonneg _)) _
    _ = ((d:ℝ)*Real.exp (d*y))*(Real.exp (T*Y/6)-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hF hE

theorem crossoverArcShortArcSecondMoment_circle_zeroTime_error {S : ℝ≥0} (hS : 0<S)
    (d : unitInterval) {y Y : ℝ} (hy : 0≤y) (hY : y≤Y) :
    |crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d y-(d:ℝ)*Real.exp (d*y)| ≤
      Real.exp Y*(Real.exp ((S:ℝ)*Y/6)-1) := by
  have ht := inv_pos.mpr hS
  have h := crossoverArcShortArcSecondMoment_zeroTime_error (continuous_crossoverArcCircleHeatValue ht)
    (crossoverArcCircleHeatValue_nonneg _) (crossoverArcCircleHeatValue_periodic _) (integral_crossoverArcCircleHeatValue ht)
    d S.coe_nonneg hy hY
  simpa only [abs_of_nonneg h.1] using h.2

end NHBandPoisson
