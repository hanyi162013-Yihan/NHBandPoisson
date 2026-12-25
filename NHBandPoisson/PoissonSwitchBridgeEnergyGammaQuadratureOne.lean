module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureLaplaceLimit
public import NHBandPoisson.NonnegativeLaplaceUniqueness

/-! The one-node rule reproduces the original shifted gamma law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 3600000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureLaplace_one (u : ℝ) (N : ℕ) :
    poissonSwitchBridgeEnergyGammaQuadratureLaplace u N (by decide : 0 < 1) =
      poissonSwitchBridgeEnergyShiftedGammaLaplace u N := by
  let hd : 0 < 1 := by decide
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let S := poissonSwitchBridgeSineVariancePowerTail 2 N
  let T := poissonSwitchBridgeSineVariancePowerTail 3 N
  have hS : 0 < S := poissonSwitchBridgeSineVariancePowerTail_pos (by decide) N
  have hT : 0 < T := poissonSwitchBridgeSineVariancePowerTail_pos (by decide) N
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp Q.nodes_card
  have hW : Q.weight x = S := by
    have h := poissonSwitchBridgeEnergyGammaQuadrature_moments N hd (j:=0) (by decide)
    change (∑ t ∈ Q.nodes,Q.weight t*t^0) = S at h
    rw [hx,Finset.sum_singleton,pow_zero,mul_one] at h
    exact h
  have hX : x = T/S := by
    have h := poissonSwitchBridgeEnergyGammaQuadrature_moments N hd (j:=1) (by decide)
    change (∑ t ∈ Q.nodes,Q.weight t*t^1) = T at h
    rw [hx,Finset.sum_singleton,pow_one,hW] at h
    exact (eq_div_iff hS.ne').mpr (by simpa only [mul_comm x S] using h)
  have hShift : poissonSwitchBridgeEnergyGammaQuadratureShift N hd =
      poissonSwitchBridgeEnergyGammaShift N := by
    unfold poissonSwitchBridgeEnergyGammaQuadratureShift poissonSwitchBridgeEnergyGammaShift
    change poissonSwitchBridgeEnergyOmittedMean N-(∑ t ∈ Q.nodes,Q.weight t/t) =
      poissonSwitchBridgeEnergyOmittedMean N-S^2/T
    rw [hx,Finset.sum_singleton,hW,hX]
    field_simp [hS.ne',hT.ne']
  have hScale : 2*x = poissonSwitchBridgeEnergyGammaScale N := by
    unfold poissonSwitchBridgeEnergyGammaScale
    rw [hX]
    ring
  have hShape : Q.weight x/(2*x^2) = poissonSwitchBridgeEnergyGammaShape N := by
    unfold poissonSwitchBridgeEnergyGammaShape
    rw [hW,hX]
    change S/(2*(T/S)^2) = S^3/(2*T^2)
    field_simp [hS.ne',hT.ne']
  have hSum : (∑ t : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd,
      poissonSwitchBridgeEnergyGammaQuadratureShape t*Real.log
        (1+u*poissonSwitchBridgeEnergyGammaQuadratureScale t)) =
      poissonSwitchBridgeEnergyGammaShape N*Real.log (1+u*poissonSwitchBridgeEnergyGammaScale N) := by
    change (∑ t : Q.nodes, Q.weight t.val/(2*t.val^2)*Real.log (1+u*(2*t.val))) = _
    rw [Q.nodes.sum_coe_sort (fun t ↦ Q.weight t/(2*t^2)*Real.log (1+u*(2*t))),
      hx,Finset.sum_singleton,hShape,hScale]
  unfold poissonSwitchBridgeEnergyGammaQuadratureLaplace poissonSwitchBridgeEnergyGammaQuadratureOmittedLogLaplace
    poissonSwitchBridgeEnergyShiftedGammaLaplace
  rw [hShift,hSum]

theorem poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_one (N : ℕ) :
    poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (by decide : 0 < 1) =
      poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N := by
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_nonnegative_laplace
    (ae_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_nonneg N (by decide))
    (ae_poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw_nonneg N)
  intro u hu
  rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (by decide) hu,
    integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw hu,
    poissonSwitchBridgeEnergyGammaQuadratureLaplace_one]

end NHBandPoisson.PlanarPoissonSample
