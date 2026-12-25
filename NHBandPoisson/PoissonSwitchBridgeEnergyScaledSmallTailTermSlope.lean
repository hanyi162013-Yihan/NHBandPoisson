module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailScaledSeries
public import NHBandPoisson.ReciprocalGaussianGammaFactorSlope
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The derivatives of the rescaled small-energy summands have
an explicit bound with exponential decay in the squared parameter. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyScaledSmallTailTermSlope (x : ℝ) (n : ℕ) : ℝ :=
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
  let d := (b n)^2-(b 0)^2
  reciprocalSqrtSeriesCoefficient n*Real.exp (-d/x)*
    (d/x^2*reciprocalGaussianGammaFactor (b n) x+reciprocalGaussianGammaFactorSlope (b n) x)

theorem hasDerivAt_poissonSwitchBridgeEnergyScaledSmallTailTerm {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasDerivAt (fun y ↦ poissonSwitchBridgeEnergyScaledSmallTailTerm y n)
      (poissonSwitchBridgeEnergyScaledSmallTailTermSlope x n) x := by
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
  let d := (b n)^2-(b 0)^2
  let c := reciprocalSqrtSeriesCoefficient n
  have hR : HasDerivAt (fun y : ℝ ↦ -d/y) (d/x^2) x := by
    simpa only [div_eq_mul_inv,neg_mul_neg] using (hasDerivAt_inv hx.ne').const_mul (-d)
  have h := (hR.exp.mul (hasDerivAt_reciprocalGaussianGammaFactor
    (poissonSwitchBridgeEnergySmallTailSeriesParameter_pos n) hx)).const_mul c
  have hEq : -(d : ℝ) = (b 0)^2-(b n)^2 := by unfold d; ring
  change HasDerivAt (fun y ↦ c*Real.exp (((b 0)^2-(b n)^2)/y)*reciprocalGaussianGammaFactor (b n) y)
    (c*Real.exp (-d/x)*(d/x^2*reciprocalGaussianGammaFactor (b n) x+reciprocalGaussianGammaFactorSlope (b n) x)) x
  convert h using 1
  · funext y
    change c*Real.exp (((b 0)^2-(b n)^2)/y)*reciprocalGaussianGammaFactor (b n) y =
      c*(Real.exp (-d/y)*reciprocalGaussianGammaFactor (b n) y)
    rw [hEq,mul_assoc]
  · ring

theorem poissonSwitchBridgeEnergyScaledSmallTailTermSlope_zero (x : ℝ) :
    poissonSwitchBridgeEnergyScaledSmallTailTermSlope x 0 =
      reciprocalGaussianGammaFactorSlope (poissonSwitchBridgeEnergySmallTailSeriesParameter 0) x := by
  simp only [poissonSwitchBridgeEnergyScaledSmallTailTermSlope,sub_self,neg_zero,zero_div,Real.exp_zero,
    reciprocalSqrtSeriesCoefficient_zero,one_mul,mul_one,zero_mul,zero_add]

theorem poissonSwitchBridgeEnergySmallTailSeriesParameter_zero_le (n : ℕ) :
    poissonSwitchBridgeEnergySmallTailSeriesParameter 0 ≤ poissonSwitchBridgeEnergySmallTailSeriesParameter n := by
  unfold poissonSwitchBridgeEnergySmallTailSeriesParameter
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    poissonSwitchBridgeEnergyLaplaceRootScale_pos.le

private theorem mul_exp_neg_div_le {d x : ℝ} (hx : 0 < x) :
    d*Real.exp (-d/x) ≤ (2*x)*Real.exp (-d/(2*x)) := by
  have hA : (d/(2*x))*Real.exp (-d/(2*x)) ≤ 1 := by
    have hd : d/(2*x) ≤ Real.exp (d/(2*x)) := by linarith [Real.add_one_le_exp (d/(2*x))]
    refine (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,show d/(2*x)+ -d/(2*x) = 0 by ring,Real.exp_zero]
  calc
    _ = ((2*x)*Real.exp (-d/(2*x)))*((d/(2*x))*Real.exp (-d/(2*x))) := by
      rw [show -d/x = -d/(2*x)+ -d/(2*x) by ring,Real.exp_add]
      field_simp [hx.ne']
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hA

set_option maxHeartbeats 4100000 in
theorem norm_poissonSwitchBridgeEnergyScaledSmallTailTermSlope_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
    let β := (b 0)^2
    let Z := 1/(Real.sqrt Real.pi*Real.sqrt (b 0))
    let d := (b n)^2-β
    ‖poissonSwitchBridgeEnergyScaledSmallTailTermSlope x n‖ ≤
      (2/x+3/(16*β))*Z*reciprocalSqrtSeriesCoefficient n*Real.exp (-d/(2*x)) := by
  intro b β Z d
  let δ := 3/(16*β)
  let c := reciprocalSqrtSeriesCoefficient n
  let F := reciprocalGaussianGammaFactor (b n)
  let D := reciprocalGaussianGammaFactorSlope (b n)
  let E := Real.exp (-d/x)
  let e := Real.exp (-d/(2*x))
  have hb (m : ℕ) : 0 < b m := poissonSwitchBridgeEnergySmallTailSeriesParameter_pos m
  have hβ : 0 < β := sq_pos_of_pos (hb 0)
  have hZ : 0 ≤ Z := by unfold Z; positivity [hb 0]
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hc : 0 ≤ c := (reciprocalSqrtSeriesCoefficient_pos n).le
  have hd : 0 ≤ d := (by positivity : 0 ≤ 8*β*(n:ℝ)).trans
    (poissonSwitchBridgeEnergySeriesParameter_sq_sub_ge n)
  have hZ' : 1/(Real.sqrt Real.pi*Real.sqrt (b n)) ≤ Z :=
    div_le_div_of_nonneg_left zero_le_one (by positivity [hb 0])
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (poissonSwitchBridgeEnergySmallTailSeriesParameter_zero_le n)) (Real.sqrt_nonneg _))
  have hF := reciprocalGaussianGammaFactor_bounds (hb n) hx.le
  have hS : |D x| ≤ δ*Z := by
    have hA : 3/(16*(b n)^2) ≤ δ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by unfold d at hd; linarith only [hd]) (by norm_num))
    exact (abs_reciprocalGaussianGammaFactorSlope_le (hb n) hx).trans
      (mul_le_mul hA hZ' (by positivity) hδ)
  have hExp : E ≤ e := by
    change Real.exp (-d/x) ≤ Real.exp (-d/(2*x))
    apply Real.exp_le_exp.mpr
    have h : d/(2*x) ≤ d/x := div_le_div_of_nonneg_left hd hx (by linarith)
    simpa only [neg_div] using neg_le_neg h
  have hDE : d*E ≤ (2*x)*e := mul_exp_neg_div_le hx
  have hN : 0 ≤ d/x^2 := by positivity
  have hSum : |d/x^2*F x+D x| ≤ d/x^2*Z+δ*Z := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hS)
    rw [abs_mul,abs_of_nonneg hN,abs_of_nonneg hF.1]
    exact mul_le_mul_of_nonneg_left (hF.2.trans hZ') hN
  change ‖c*E*(d/x^2*F x+D x)‖ ≤ (2/x+δ)*Z*c*e
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hc (Real.exp_pos _).le)]
  calc
    _ ≤ c*E*(d/x^2*Z+δ*Z) := mul_le_mul_of_nonneg_left hSum (by positivity [Real.exp_pos (-d/x)])
    _ = c*Z*((d*E)/x^2+δ*E) := by ring
    _ ≤ c*Z*(((2*x)*e)/x^2+δ*e) := mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right hDE (sq_nonneg _)) (mul_le_mul_of_nonneg_left hExp hδ))
      (mul_nonneg hc hZ)
    _ = _ := by field_simp [hx.ne']

end NHBandPoisson.PlanarPoissonSample
