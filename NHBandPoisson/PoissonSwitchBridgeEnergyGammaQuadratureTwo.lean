module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureLaplaceLimit
public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureTwoNodes
public import NHBandPoisson.NonnegativeLaplaceUniqueness

/-! The two-node rule reproduces the original two-gamma law. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 3600000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureLaplace_two (u : ℝ) (N : ℕ) :
    poissonSwitchBridgeEnergyGammaQuadratureLaplace u N (by decide : 0 < 2) =
      poissonSwitchBridgeEnergyTwoGammaLaplace u N := by
  classical
  let hd : 0 < 2 := by decide
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let x := poissonSwitchBridgeEnergyQuadratureNode N false
  let y := poissonSwitchBridgeEnergyQuadratureNode N true
  obtain ⟨_,hx,hy,_⟩ := poissonSwitchBridgeEnergyQuadrature_nodes N
  have hxy : x ≠ y := (hx.trans hy).ne
  obtain ⟨hNodes,hWX,hWY⟩ := poissonSwitchBridgeEnergyGammaQuadrature_two_nodes_and_weights N
  change Q.nodes = {x,y} at hNodes
  change Q.weight x = poissonSwitchBridgeEnergyQuadratureWeight N false at hWX
  change Q.weight y = poissonSwitchBridgeEnergyQuadratureWeight N true at hWY
  have hShift : poissonSwitchBridgeEnergyGammaQuadratureShift N hd =
      poissonSwitchBridgeEnergyTwoGammaShift N := by
    unfold poissonSwitchBridgeEnergyGammaQuadratureShift
    change poissonSwitchBridgeEnergyOmittedMean N-(∑ t ∈ Q.nodes,Q.weight t/t) = _
    rw [hNodes,Finset.sum_pair hxy,hWX,hWY]
    rfl
  have hSum : (∑ t : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd,
      poissonSwitchBridgeEnergyGammaQuadratureShape t*Real.log (1+u*poissonSwitchBridgeEnergyGammaQuadratureScale t)) =
      poissonSwitchBridgeEnergyTwoGammaShape N false*Real.log (1+u*poissonSwitchBridgeEnergyTwoGammaScale N false)+
        poissonSwitchBridgeEnergyTwoGammaShape N true*Real.log (1+u*poissonSwitchBridgeEnergyTwoGammaScale N true) := by
    change (∑ t : Q.nodes, Q.weight t.val/(2*t.val^2)*Real.log (1+u*(2*t.val))) = _
    rw [Q.nodes.sum_coe_sort (fun t ↦ Q.weight t/(2*t^2)*Real.log (1+u*(2*t))),
      hNodes,Finset.sum_pair hxy,hWX,hWY]
    rfl
  unfold poissonSwitchBridgeEnergyGammaQuadratureLaplace poissonSwitchBridgeEnergyGammaQuadratureOmittedLogLaplace
    poissonSwitchBridgeEnergyTwoGammaLaplace
  rw [hShift,hSum]
  congr 2
  ring

theorem poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_two (N : ℕ) :
    poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (by decide : 0 < 2) =
      poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw N := by
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_nonnegative_laplace
    (ae_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_nonneg N (by decide))
    (ae_poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw_nonneg N)
  intro u hu
  rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (by decide) hu,
    integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw hu,
    poissonSwitchBridgeEnergyGammaQuadratureLaplace_two]

end NHBandPoisson.PlanarPoissonSample
