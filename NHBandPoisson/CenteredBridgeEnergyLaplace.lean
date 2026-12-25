module

public import NHBandPoisson.CenteredBridgeEnergyMoments
public import NHBandPoisson.PoissonSwitchCenteredBridgeEnergyLaplace

/-! The exact Laplace transform of the limiting ring energy. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

open PlanarPoissonSample

theorem integral_exp_neg_mul_quadraticRingCenteredBridgeEnergyLaw
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {a : ℝ} (ha : 0 < a) :
    (∫ x, Real.exp (-a*x) ∂(quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ)) =
      let v := 1 / (2 * (1-q) / 3)
      let x := Real.sqrt (a*v/2)
      x / Real.sinh x := by
  let X := C(unitInterval, ℝ)
  let Q := (poissonSwitchBrownianBridgePathLaw : Measure X)
  let c := quadraticRingBridgeScale q
  let S := c • unitIntervalCenteredPath
  let E (x : ℝ) := Real.exp (-a*x)
  have hS : Measurable S := S.continuous.measurable
  have hH := continuous_unitIntervalPathEnergy.measurable
  have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hc : 0 < c := quadraticRingBridgeScale_pos hq'
  have hScale : c^2*poissonSwitchVarianceRate = 1/(2*(1-q)/3) :=
    sq_quadraticRingBridgeScale_mul_varianceRate hq'
  change (∫ x, E x ∂(quadraticRingCenteredBridgeLaw q hq hq' : Measure X).map
    unitIntervalPathEnergy) = _
  rw [toMeasure_quadraticRingCenteredBridgeLaw_eq hq hq']
  change (∫ x, E x ∂(Q.map S).map unitIntervalPathEnergy) = _
  rw [Measure.map_map hH hS,integral_map (hH.comp hS).aemeasurable hE.aestronglyMeasurable]
  have he (f : X) : E ((unitIntervalPathEnergy ∘ S) f) =
      Real.exp (-(a*c^2)*unitIntervalPathEnergy (unitIntervalCenteredPath f)) := by
    change Real.exp (-a*unitIntervalPathEnergy (c • unitIntervalCenteredPath f)) = _
    rw [unitIntervalPathEnergy_smul]
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_neg_mul_poissonSwitchCenteredBridgeEnergy (mul_pos ha (sq_pos_of_pos hc))]
  simp only [mul_assoc,hScale]

theorem integral_exp_neg_mul_quadraticRingCenteredBridgeEnergyLaw_origin {a : ℝ} (ha : 0 < a) :
    (∫ x, Real.exp (-a*x) ∂(quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ)) =
      let x := Real.sqrt (3*a/4)
      x / Real.sinh x := by
  rw [integral_exp_neg_mul_quadraticRingCenteredBridgeEnergyLaw le_rfl zero_lt_one ha]
  have he : a * (1 / (2 * (1 - (0:ℝ)) / 3)) / 2 = 3 * a / 4 := by ring
  dsimp only []
  rw [he]

end NHBandPoisson
