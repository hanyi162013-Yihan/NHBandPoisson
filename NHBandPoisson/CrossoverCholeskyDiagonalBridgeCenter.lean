module

public import NHBandPoisson.CrossoverCholeskyDiagonalBridgeProjection
public import NHBandPoisson.CrossoverFreeCholeskyShapeLaw

/-! The scalar log determinant of the zero-endpoint diagonal drivers
has exactly the Brownian bridge law at rank times the cone time. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "H[" k "]" => (Fin k→P)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

theorem map_crossoverCholeskyDiagonalBridgeLaw_logDet {T : ℝ} (hT : 0<T) (k : ℕ) :
    (Measure.pi (fun _ : Fin (k+1) ↦ (crossoverCholeskyDiagonalBridgeLaw T:Measure P))).map
      (fun p ↦ (2:ℝ) • crossoverBrownianDriverSum k p)=
      (crossoverBrownianBridgePathLaw (((k+1:ℕ):ℝ)*T):Measure P) := by
  let μ : Measure X[k+1] := crossoverFreeWeylCholeskyState hT k
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let π := Measure.pi (fun i : Fin (k+1) ↦ (crossoverCholeskyDiagonalFreePathLaw T (v i.val):Measure P))
  let A := crossoverCholeskyStateHistories (k+1)
  let B (p : H[k+1]) (i : Fin (k+1)) := unitIntervalBridge (p i)
  let S (p : H[k+1]) := (2:ℝ) • crossoverBrownianDriverSum k p
  let L := crossoverCholeskyLogDetPath (k+1)
  have hA : Measurable A := measurable_crossoverCholeskyStateHistories _
  have hB : Measurable B := measurable_pi_iff.mpr fun i ↦
    continuous_unitIntervalBridge.measurable.comp (measurable_pi_apply i)
  have hS : Measurable S := by unfold S; fun_prop
  have hL : Measurable L := (continuous_crossoverCholeskyLogDetPath _).measurable
  have hMap : μ.map A=π := by
    have h := congrArg (fun m : ProbabilityMeasure H[k+1] ↦ (m:Measure H[k+1]))
      (map_crossoverFreeCholeskyState_logHistories hT v k)
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_pi,
      Measure.map_map (continuous_crossoverCholeskyLogHistories _).measurable measurable_fst] at h
    exact h
  have hComp : S ∘ B ∘ A=unitIntervalBridge ∘ L := by
    funext x
    apply ContinuousMap.ext
    intro t
    change S (B (A x)) t=unitIntervalBridge (L x) t
    unfold L
    rw [unitIntervalBridge_apply,crossoverCholeskyLogDetPath_eq_sum_histories]
    simp only [S, B, ContinuousMap.smul_apply, smul_eq_mul,
      crossoverBrownianDriverSum,sum_apply,ContinuousLinearMap.proj_apply,
      ContinuousMap.sum_apply,unitIntervalBridge_apply]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  have hW := map_crossoverBrownianFreeDriverLaw_bridge_endpoint
    (show 0≤(((k+1:ℕ):ℝ)*T) by positivity)
  have hWfst := congrArg (Measure.map Prod.fst) hW
  simp only [Measure.map_map measurable_fst
    (continuous_unitIntervalBridge.measurable.prodMk (continuous_eval_const (1:unitInterval)).measurable),
    Function.comp_def,Measure.map_fst_prod,measure_univ,one_smul] at hWfst
  rw [← map_crossoverCholeskyDiagonal_product_bridge hT.le (k+1) v]
  change (π.map B).map S=_
  rw [← hMap,Measure.map_map hB hA,Measure.map_map hS (hB.comp hA),hComp,
    ← Measure.map_map continuous_unitIntervalBridge.measurable hL,
    show μ.map L=_ from map_crossoverFreeWeylCholeskyState_logDetPath hT k]
  exact hWfst

end NHBandPoisson
