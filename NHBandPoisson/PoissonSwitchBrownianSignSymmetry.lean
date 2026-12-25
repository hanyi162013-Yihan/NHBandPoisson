module

public import NHBandPoisson.PoissonSwitchBrownianGridCrossing

/-! Symmetric grid increments give sign symmetry of the full
Brownian switch path and of its endpoint-centered bridge. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 6000000 in
theorem poissonSwitchBrownianPathLaw_map_neg :
    poissonSwitchBrownianPathLaw.map (fun f : C(unitInterval, ℝ) ↦ -f) = poissonSwitchBrownianPathLaw := by
  apply probabilityMeasure_eq_of_unitDyadicPathEval
  intro m
  apply ProbabilityMeasure.toMeasure_injective
  let n := 2^m
  let t := unitDyadicGrid m
  let Q := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
  let ν (i : Fin n) :=
    gaussianReal 0 ((((t i.succ:ℝ)-(t i.castSucc:ℝ))*poissonSwitchVarianceRate).toNNReal)
  have (i : Fin n) : IsProbabilityMeasure (ν i) := by unfold ν; infer_instance
  let P := Measure.pi ν
  let e := unitDyadicPathEval m
  let s := switchIncrementPrefixSum (k:=n)
  let N (f : C(unitInterval, ℝ)) := -f
  let U (x : Fin n → ℝ) := -x
  let V (y : Fin (n+1) → ℝ) := -y
  have hN : Measurable N := continuous_neg.measurable
  have hU : Measurable U := continuous_neg.measurable
  have hV : Measurable V := continuous_neg.measurable
  have hE : Measurable e := (continuous_unitDyadicPathEval m).measurable
  have hS : Measurable s := (continuous_switchIncrementPrefixSum n).measurable
  have hEN : e ∘ N = V ∘ e := by funext f i; rfl
  have hVS : V ∘ s = s ∘ U := by
    funext x i
    change -(switchIncrementPrefixSum x i) = switchIncrementPrefixSum (-x) i
    simp only [switchIncrementPrefixSum,Pi.neg_apply,Finset.sum_neg_distrib]
  have hSym : P.map U = P := by
    have he : reflectSwitchWalkAfter (0:Fin (n+1)) = U := by
      funext x i
      change (if (0:Fin (n+1)).val ≤ i.val then -x i else x i) = -x i
      simp only [Fin.val_zero,Nat.zero_le,ite_true]
    rw [← he]
    exact map_pi_reflectSwitchWalkAfter ν
      (fun i ↦ by unfold ν; rw [gaussianReal_map_neg,neg_zero]) 0
  have hMap : Q.map e = P.map s := map_poissonSwitchBrownianPathLaw_unitDyadicGrid m
  change (Q.map N).map e = Q.map e
  calc
    _ = (Q.map e).map V := by rw [Measure.map_map hE hN,Measure.map_map hV hE,hEN]
    _ = (P.map U).map s := by rw [hMap,Measure.map_map hV hS,Measure.map_map hS hU,hVS]
    _ = _ := by rw [hSym,hMap]

theorem poissonSwitchBrownianBridgePathLaw_map_neg :
    poissonSwitchBrownianBridgePathLaw.map (fun f : C(unitInterval, ℝ) ↦ -f) =
      poissonSwitchBrownianBridgePathLaw := by
  let N (f : C(unitInterval, ℝ)) := -f
  let Q := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
  have hN : Measurable N := continuous_neg.measurable
  have hB : Measurable unitIntervalBridge := continuous_unitIntervalBridge.measurable
  have he : N ∘ unitIntervalBridge = unitIntervalBridge ∘ N := by
    funext f
    ext t
    change -(unitIntervalBridge f t) = unitIntervalBridge (-f) t
    rw [unitIntervalBridge_apply,unitIntervalBridge_apply]
    simp only [ContinuousMap.neg_apply]
    ring
  have hS := congrArg (fun P : ProbabilityMeasure C(unitInterval, ℝ) ↦ (P:Measure C(unitInterval, ℝ)))
    poissonSwitchBrownianPathLaw_map_neg
  change Q.map N = Q at hS
  apply ProbabilityMeasure.toMeasure_injective
  change (Q.map unitIntervalBridge).map N = Q.map unitIntervalBridge
  rw [Measure.map_map hN hB,he,← Measure.map_map hB hN,hS]

end NHBandPoisson.PlanarPoissonSample
