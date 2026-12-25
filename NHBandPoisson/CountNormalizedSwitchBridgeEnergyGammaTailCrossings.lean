module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyGammaOrderLimit
public import NHBandPoisson.EqualMeanNonnegativeTailCrossings
public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureOrderMonotonicity

/-! Every finite gamma comparison crosses the exact energy tail.
The same crossing property holds between any two gamma orders. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem exists_positive_gammaQuadrature_tail_crossings (N : ℕ) {d : ℕ} (hd : 0 < d) :
    let P := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
    let Q := (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd : Measure ℝ)
    (∃ x > (0:ℝ), Q.real (Ioi x) < P.real (Ioi x)) ∧
      (∃ y > (0:ℝ), P.real (Ioi y) < Q.real (Ioi y)) := by
  let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let Q := poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd
  have hP := integrable_id_and_integral_poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hQ := integrable_id_and_mean_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd
  have hLT : (∫ x, Real.exp (-1*x) ∂(Q : Measure ℝ)) <
      ∫ x, Real.exp (-1*x) ∂(P : Measure ℝ) := by
    rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd zero_le_one,
      integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw zero_le_one]
    exact poissonSwitchBridgeEnergyGammaQuadratureLaplace_lt N hd (by positivity)
  have hNe : P ≠ Q := by
    intro h
    rw [h] at hLT
    exact lt_irrefl _ hLT
  exact exists_positive_tail_crossings_of_equal_mean hNe
    ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
    (ae_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_nonneg N hd)
    hP.1 hQ.1 (hP.2.trans hQ.2.symm)

theorem exists_positive_gammaQuadrature_order_tail_crossings (N : ℕ) {d e : ℕ} (hde : d < e) :
    let P := (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (Nat.succ_pos d) : Measure ℝ)
    let Q := (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N (Nat.succ_pos e) : Measure ℝ)
    (∃ x > (0:ℝ), Q.real (Ioi x) < P.real (Ioi x)) ∧
      (∃ y > (0:ℝ), P.real (Ioi y) < Q.real (Ioi y)) := by
  let hd := Nat.succ_pos d
  let he := Nat.succ_pos e
  let P := poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd
  let Q := poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N he
  have hP := integrable_id_and_mean_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd
  have hQ := integrable_id_and_mean_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N he
  have hLT : (∫ x, Real.exp (-1*x) ∂(P : Measure ℝ)) <
      ∫ x, Real.exp (-1*x) ∂(Q : Measure ℝ) := by
    rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd zero_le_one,
      integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N he zero_le_one]
    exact strictMono_poissonSwitchBridgeEnergyGammaQuadratureLaplace_in_order N (by positivity) hde
  have hNe : P ≠ Q := by
    intro h
    rw [h] at hLT
    exact lt_irrefl _ hLT
  exact exists_positive_tail_crossings_of_equal_mean hNe
    (ae_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_nonneg N hd)
    (ae_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw_nonneg N he)
    hP.1 hQ.1 (hP.2.trans hQ.2.symm)

end NHBandPoisson.PlanarPoissonSample
