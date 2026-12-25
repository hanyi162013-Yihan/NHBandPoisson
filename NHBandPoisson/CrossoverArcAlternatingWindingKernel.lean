module

public import NHBandPoisson.CrossoverArcBalancedBridgeWord
public import NHBandPoisson.CrossoverArcCircleHeatFourier
public import NHBandPoisson.CrossoverRankOneWinding

/-! The alternating bridge expectation and signed winding sum give the
circle heat kernel evaluated at the combined increment length. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem integral_crossoverArcAlternatingBridgeWord
    {I : Type*} [Fintype I] {T : ℝ} (hT : 0≤T) (a b : I→unitInterval) (z : ℂ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let S := crossoverArcBridgeIncrementSum a b
    (∫ f : P×P, Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ)+z) ∂μ.prod μ)=
      Complex.exp z := by
  intro μ S
  have hNeg (f : P) : crossoverArcBridgeIncrementSum b a f=-(S f) := by
    unfold S crossoverArcBridgeIncrementSum
    rw [← Finset.sum_neg_distrib]
    simp only [neg_sub]
  have h := integral_crossoverArcBridgeIncrementSum_balanced hT b a
  change (∫ f : P×P,
    Complex.exp ((crossoverArcBridgeIncrementSum b a f.1:ℂ)-
      Complex.I*(crossoverArcBridgeIncrementSum b a f.2:ℂ)) ∂μ.prod μ)=1 at h
  simp only [hNeg, Complex.ofReal_neg, mul_neg, sub_neg_eq_add] at h
  have hMul (f : P×P) :
      Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ)+z) =
        Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ))*Complex.exp z := Complex.exp_add _ _
  simp only [hMul]
  rw [integral_mul_const, h, one_mul]

theorem crossoverArcAlternatingBridgeWinding_eq_heat
    {I : Type*} [Fintype I] {T : ℝ≥0} (hT : 0<T) (a b : I→unitInterval) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let S := crossoverArcBridgeIncrementSum a b
    let s : ℝ := ∑ i, ((b i:ℝ)-a i)
    (∑' m : ℤ, (-1:ℂ)^m * ∫ f : P×P,
      Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ)+
        (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)+2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(s:ℂ))) ∂μ.prod μ)=
      (crossoverArcCircleHeatValue T⁻¹ (1/2+s):ℂ) := by
  intro μ S s
  have hT₀ : 0≤(T:ℝ) := T.coe_nonneg
  calc
    _ = ∑' m : ℤ, (-1:ℂ)^m * Complex.exp
        (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)+2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(s:ℂ)) := by
      apply tsum_congr
      intro m
      exact congrArg (fun k : ℂ ↦ (-1:ℂ)^m*k)
        (integral_crossoverArcAlternatingBridgeWord hT₀ a b _)
    _ = _ := by
      rw [add_comm (1/2:ℝ) s]
      simpa only [sub_zero, crossoverRankOneMarkDensity, crossoverArcCircleHeatValue,
        AddCircle.coe_zero, AddCircle.coe_add] using
        crossoverRankOne_signedWindingSeries_eq_markDensity T hT 0 s

end NHBandPoisson
