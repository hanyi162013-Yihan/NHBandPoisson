module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureBiasBounds
public import NHBandPoisson.WeightedNatProbability

/-! The squared orthogonal-polynomial residual gives a discrete
probability law for the positive transform defect. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyGammaQuadratureBiasWeight (N : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) : ℝ :=
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let x := poissonSwitchBridgeTailSineVariance N k
  x^2*(Q.nodal.eval x)^2/poissonSwitchBridgeEnergyGammaQuadratureDefect N hd

theorem poissonSwitchBridgeEnergyGammaQuadratureBiasWeight_nonneg (N : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    0 ≤ poissonSwitchBridgeEnergyGammaQuadratureBiasWeight N hd k :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (poissonSwitchBridgeEnergyGammaQuadratureDefect_pos N hd).le

theorem summable_poissonSwitchBridgeEnergyGammaQuadratureBiasWeight (N : ℕ) {d : ℕ} (hd : 0 < d) :
    Summable (poissonSwitchBridgeEnergyGammaQuadratureBiasWeight N hd) := by
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  have h := summable_weighted_polynomial_eval
    (fun k ↦ ⟨(poissonSwitchBridgeTailSineVariance_interior N k).1.le,
      (poissonSwitchBridgeTailSineVariance_interior N k).2.le⟩)
    (summable_poissonSwitchBridgeTailSineVariance_sq N) (Q.nodal*Q.nodal)
  have he := h.div_const (poissonSwitchBridgeEnergyGammaQuadratureDefect N hd)
  change Summable (fun k : ℕ ↦ (poissonSwitchBridgeTailSineVariance N k)^2*
    (Q.nodal.eval (poissonSwitchBridgeTailSineVariance N k))^2/
      poissonSwitchBridgeEnergyGammaQuadratureDefect N hd)
  simpa only [eval_mul,pow_two] using he

theorem tsum_poissonSwitchBridgeEnergyGammaQuadratureBiasWeight (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ∑' k, poissonSwitchBridgeEnergyGammaQuadratureBiasWeight N hd k = 1 := by
  unfold poissonSwitchBridgeEnergyGammaQuadratureBiasWeight
  rw [tsum_div_const,← poissonSwitchBridgeEnergyGammaQuadratureDefect_eq_tsum N hd,
    div_self (poissonSwitchBridgeEnergyGammaQuadratureDefect_pos N hd).ne']

def poissonSwitchBridgeEnergyGammaQuadratureBiasIndexLaw (N : ℕ) {d : ℕ} (hd : 0 < d) : ProbabilityMeasure ℕ :=
  weightedNatProbability (poissonSwitchBridgeEnergyGammaQuadratureBiasWeight N hd)
    (poissonSwitchBridgeEnergyGammaQuadratureBiasWeight_nonneg N hd)
    (summable_poissonSwitchBridgeEnergyGammaQuadratureBiasWeight N hd)
    (tsum_poissonSwitchBridgeEnergyGammaQuadratureBiasWeight N hd)

theorem integral_poissonSwitchBridgeEnergyGammaQuadratureBiasIndexLaw (N : ℕ) {d : ℕ} (hd : 0 < d)
    {F : ℕ → ℝ} (hF : Integrable F (poissonSwitchBridgeEnergyGammaQuadratureBiasIndexLaw N hd : Measure ℕ)) :
    (∫ k, F k ∂(poissonSwitchBridgeEnergyGammaQuadratureBiasIndexLaw N hd : Measure ℕ)) =
      ∑' k, poissonSwitchBridgeEnergyGammaQuadratureBiasWeight N hd k*F k :=
  integral_weightedNatProbability _ _ _ hF

end NHBandPoisson.PlanarPoissonSample
