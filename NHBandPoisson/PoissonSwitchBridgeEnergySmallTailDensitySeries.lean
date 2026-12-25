module

public import NHBandPoisson.PoissonSwitchBridgeEnergyScaledSmallTailSeriesSlope
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailPrefactor
public import NHBandPoisson.PoissonSwitchBridgeEnergyDerivativeChainLimit
public import NHBandPoisson.RealDensityDerivativeChainUnique
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! A pointwise small-energy series for the bridge density follows by
differentiating the continuous distribution function on the positive axis. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem eqOn_exp_mul_poissonSwitchBridgeEnergyRawCDF_scaledSeries :
    let β := (poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2
    let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
    EqOn (fun x : ℝ ↦ Real.exp (β/x)*(poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x))
      (fun x : ℝ ↦ K*poissonSwitchBridgeEnergyScaledSmallTailRealSeries x) (Ioi 0) := by
  intro β K
  have hDiv : ContinuousOn (fun x : ℝ ↦ β/x) (Ioi 0) :=
    continuousOn_const.div continuous_id.continuousOn (fun x hx ↦ (show 0 < x from hx).ne')
  have hF : ContinuousOn (fun x : ℝ ↦ Real.exp (β/x)*(poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x))
      (Ioi 0) :=
    (Real.continuous_exp.comp_continuousOn hDiv).mul continuous_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic.continuousOn
  have hS : ContinuousOn poissonSwitchBridgeEnergyScaledSmallTailRealSeries (Ioi 0) := fun x hx ↦
    (summable_and_hasDerivAt_poissonSwitchBridgeEnergyScaledSmallTailRealSeries hx).2.continuousAt.continuousWithinAt
  refine Measure.eqOn_open_of_ae_eq (μ:=volume) ?_ isOpen_Ioi hF (hS.const_mul K)
  filter_upwards [ae_restrict_of_ae ae_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_eq_smallTailSeries,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x he hx
  rw [he]
  exact exp_mul_poissonSwitchBridgeEnergySmallTailSeries_eq_tsum hx
    (summable_poissonSwitchBridgeEnergyScaledSmallTailTerm hx)

theorem hasDerivAt_poissonSwitchBridgeEnergyRawCDF_smallTailSeries {x : ℝ} (hx : 0 < x) :
    let β := (poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2
    let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
    HasDerivAt (fun t : ℝ ↦ (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic t))
      (K*Real.exp (-β/x)*(β/x^2*poissonSwitchBridgeEnergyScaledSmallTailRealSeries x+
        poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope x)) x := by
  intro β K
  let F (t : ℝ) := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic t)
  let S := poissonSwitchBridgeEnergyScaledSmallTailRealSeries
  let D := poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope
  have hR : HasDerivAt (fun t : ℝ ↦ -β/t) (β/x^2) x := by
    simpa only [div_eq_mul_inv,neg_mul_neg] using (hasDerivAt_inv hx.ne').const_mul (-β)
  have hS := (summable_and_hasDerivAt_poissonSwitchBridgeEnergyScaledSmallTailRealSeries hx).2
  have h := (hR.exp.mul hS).const_mul K
  have h' : HasDerivAt (fun t : ℝ ↦ K*(Real.exp (-β/t)*S t))
      (K*Real.exp (-β/x)*(β/x^2*S x+D x)) x := by
    convert h using 1
    ring
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  change F t = K*(Real.exp (-β/t)*S t)
  have hEq : Real.exp (β/t)*F t = K*S t := eqOn_exp_mul_poissonSwitchBridgeEnergyRawCDF_scaledSeries ht
  calc
    _ = Real.exp (-β/t)*(Real.exp (β/t)*F t) := by
      rw [← mul_assoc,← Real.exp_add,show -β/t+β/t = 0 by ring,Real.exp_zero,one_mul]
    _ = _ := by rw [hEq]; ring

theorem hasDerivAt_poissonSwitchBridgeEnergyRawCDF_density (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic y))
      (realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0 x) x := by
  let μ := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ)
  obtain ⟨D,_⟩ := exists_poissonSwitchBridgeEnergy_density_derivativeChains 0
  change RealDensityDerivativeChain μ 0 at D
  rw [realDensityDerivativeValue_eq_of_chain D le_rfl]
  have h := hasDerivAt_cdf_of_tail_integral (D.bounds 0 le_rfl).continuous D.tailIntegral x
  have he : (fun y : ℝ ↦ 1-μ.real (Ioi y)) = (fun y : ℝ ↦ μ.real (Iic y)) := by
    funext y
    rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,sub_sub_cancel]
  rwa [he] at h

theorem realDensityDerivativeValue_poissonSwitchBridgeEnergyRawLaw_zero_eq_deriv (x : ℝ) :
    realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0 x =
      deriv (fun y : ℝ ↦ (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic y)) x :=
  (hasDerivAt_poissonSwitchBridgeEnergyRawCDF_density x).deriv.symm

theorem realDensityDerivativeValue_poissonSwitchBridgeEnergyRawLaw_smallTailSeries {x : ℝ} (hx : 0 < x) :
    let β := (poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2
    let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
    x^2*Real.exp (β/x)*realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0 x =
      β*Real.exp (β/x)*(poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)+
      K*x^2*poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope x := by
  intro β K
  let F (t : ℝ) := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic t)
  let S := poissonSwitchBridgeEnergyScaledSmallTailRealSeries
  let D := poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope
  have hEq : Real.exp (β/x)*F x = K*S x := eqOn_exp_mul_poissonSwitchBridgeEnergyRawCDF_scaledSeries hx
  have hD := (hasDerivAt_poissonSwitchBridgeEnergyRawCDF_smallTailSeries hx).deriv
  have hE : Real.exp (β/x)*Real.exp (-β/x) = 1 := by
    rw [← Real.exp_add,show β/x+ -β/x = 0 by ring,Real.exp_zero]
  rw [realDensityDerivativeValue_poissonSwitchBridgeEnergyRawLaw_zero_eq_deriv,hD]
  change x^2*Real.exp (β/x)*(K*Real.exp (-β/x)*(β/x^2*S x+D x)) =
    β*Real.exp (β/x)*F x+K*x^2*D x
  rw [mul_assoc β (Real.exp (β/x)),hEq]
  calc
    _ = (Real.exp (β/x)*Real.exp (-β/x))*(K*x^2*(β/x^2*S x+D x)) := by ring
    _ = _ := by rw [hE,one_mul]; field_simp [hx.ne']

end NHBandPoisson.PlanarPoissonSample
