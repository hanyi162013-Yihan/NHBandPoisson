module

public import NHBandPoisson.PoissonSwitchBridgeEnergyTruncation
public import NHBandPoisson.IndependentSequenceSplit

/-! The Gaussian sine coordinates make disjoint energy blocks
independent, including a finite partial sum and its whole remainder. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem indepFun_poissonSwitchBridgeEnergyPartialSum_block (N M : ℕ) :
    IndepFun (poissonSwitchBridgeEnergyPartialSum N)
      (fun f ↦ poissonSwitchBridgeEnergyPartialSum (N+M) f-poissonSwitchBridgeEnergyPartialSum N f)
      (poissonSwitchBrownianBridgePathLaw:Measure _) := by
  let L (i : ℕ) (f : C(unitInterval, ℝ)) := unitIntervalSineCoordinate i f
  have hL (k : ℕ) : Measurable (L k) := (unitIntervalSineCoordinate k).continuous.measurable
  let P (x : Fin N → ℝ) := ∑ i : Fin N, (x i)^2
  let Q (x : ℕ → ℝ) := ∑ i ∈ Finset.range M, (x i)^2
  have hP : Measurable P := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_pi_apply i : Measurable (fun x : Fin N → ℝ ↦ x i)).pow_const 2
  have hQ : Measurable Q := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_pi_apply i : Measurable (fun x : ℕ → ℝ ↦ x i)).pow_const 2
  have hInd := (iIndepFun_indepFun_nat_split
    iIndepFun_poissonSwitchBrownianBridge_sineCoordinates hL N).comp hP hQ
  convert hInd using 1
  · funext f
    unfold poissonSwitchBridgeEnergyPartialSum
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (L i f)^2) N).symm
  · funext f
    unfold poissonSwitchBridgeEnergyPartialSum
    rw [Finset.sum_range_add,add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]

theorem indepFun_poissonSwitchBridgeEnergyPartialSum_remainder (N : ℕ) :
    IndepFun (poissonSwitchBridgeEnergyPartialSum N)
      (fun f ↦ unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f)
      (poissonSwitchBrownianBridgePathLaw:Measure _) := by
  let L (i : ℕ) (f : C(unitInterval, ℝ)) := unitIntervalSineCoordinate i f
  have hL (k : ℕ) : Measurable (L k) := (unitIntervalSineCoordinate k).continuous.measurable
  let P (x : Fin N → ℝ) := ∑ i : Fin N, (x i)^2
  let Q (x : ℕ → ℝ) := (∑' i, ENNReal.ofReal ((x i)^2)).toReal
  have hP : Measurable P := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_pi_apply i : Measurable (fun x : Fin N → ℝ ↦ x i)).pow_const 2
  have hQ : Measurable Q := (Measurable.tsum fun i ↦
    ((measurable_pi_apply i : Measurable (fun x : ℕ → ℝ ↦ x i)).pow_const 2).ennreal_ofReal).ennreal_toReal
  have hInd := (iIndepFun_indepFun_nat_split
    iIndepFun_poissonSwitchBrownianBridge_sineCoordinates hL N).comp hP hQ
  convert hInd using 1
  · funext f
    unfold poissonSwitchBridgeEnergyPartialSum
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (L i f)^2) N).symm
  · funext f
    let g (i : ℕ) := (L i f)^2
    have hg : HasSum g (unitIntervalPathEnergy f) := hasSum_unitIntervalSineCoordinate_sq f
    have hTail : Summable (fun k ↦ g (k+N)) := (summable_nat_add_iff N).mpr hg.summable
    change unitIntervalPathEnergy f-(∑ i ∈ Finset.range N, g i) =
      (∑' i, ENNReal.ofReal (g (i+N))).toReal
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hTail,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm, hg.summable.sum_add_tsum_nat_add N,hg.tsum_eq])

end NHBandPoisson.PlanarPoissonSample
