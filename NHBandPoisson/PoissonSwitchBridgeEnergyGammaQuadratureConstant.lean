module

public import NHBandPoisson.BridgeVarianceMomentDeterminantRatio
public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureRate
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! The scaled quadrature defect has a closed factorial and product
formula. Its first two cases agree with the one- and two-gamma limits. -/

@[expose] public noncomputable section

namespace NHBandPoisson

private theorem prod_fin_sub_eq_factorial (d : ℕ) :
    (∏ i : Fin d, ((d:ℝ)-(i.val:ℝ))) = (d.factorial:ℝ) := by
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ (d:ℝ)-(i:ℝ))]
  have hReflect := Finset.prod_range_reflect (fun i ↦ ((i:ℝ)+1)) d
  calc
    _ = ∏ i ∈ Finset.range d, (((d-1-i:ℕ):ℝ)+1) := by
      apply Finset.prod_congr rfl
      intro i hi
      have h : i < d := Finset.mem_range.mp hi
      have hh : d-1-i+1 = d-i := by omega
      rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,hh,Nat.cast_sub h.le]
    _ = ∏ i ∈ Finset.range d, ((i:ℝ)+1) := hReflect
    _ = ∏ i ∈ Finset.range d, (((i+1:ℕ):ℝ)) := by simp only [Nat.cast_add,Nat.cast_one]
    _ = _ := by rw [← Nat.cast_prod,Finset.prod_range_add_one_eq_factorial]

namespace PlanarPoissonSample

theorem poissonSwitchBridgeEnergyGammaQuadratureDefectLimit_eq_product (d : ℕ) :
    let a := poissonSwitchVarianceRate/Real.pi^2
    poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d =
      (a^(2*d+2)*(4:ℝ)^d*(d.factorial:ℝ)^2)/
        ((4*(d:ℝ)+3)*(∏ i : Fin d, (2*(d:ℝ)+2*(i.val:ℝ)+3))^2) := by
  intro a
  have ha : 0 < a := by unfold a; positivity [poissonSwitchVarianceRate_pos]
  rw [poissonSwitchBridgeEnergyGammaQuadratureDefectLimit,
    bridgeVarianceMoment_determinant_ratio_eq_product ha d,Finset.prod_div_distrib,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,prod_fin_sub_eq_factorial]
  have hPow : ((2:ℝ)^d)^2 = (4:ℝ)^d := by
    rw [← pow_mul,mul_comm d 2,pow_mul]
    norm_num
  rw [div_pow ((2:ℝ)^d*(d.factorial:ℝ)),mul_pow,hPow,div_mul_div_comm]
  ring

theorem poissonSwitchBridgeEnergyGammaQuadratureDefectLimit_one :
    poissonSwitchBridgeEnergyGammaQuadratureDefectLimit 1 =
      (4/175)*(poissonSwitchVarianceRate/Real.pi^2)^4 := by
  rw [poissonSwitchBridgeEnergyGammaQuadratureDefectLimit_eq_product]
  simp only [Fin.prod_univ_one]
  norm_num [Nat.factorial]
  ring

theorem poissonSwitchBridgeEnergyGammaQuadratureDefectLimit_two :
    poissonSwitchBridgeEnergyGammaQuadratureDefectLimit 2 =
      (64/43659)*(poissonSwitchVarianceRate/Real.pi^2)^6 := by
  rw [poissonSwitchBridgeEnergyGammaQuadratureDefectLimit_eq_product]
  simp only [Fin.prod_univ_two]
  norm_num [Nat.factorial]
  ring

end PlanarPoissonSample

end NHBandPoisson
