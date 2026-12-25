module

public import NHBandPoisson.CrossoverBrownianShearIntervalLaw
public import NHBandPoisson.CrossoverBrownianMatrixMeshIndependence

/-! Independence of disjoint shear increments persists in the
continuum limit for each deterministic weight path. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ I[k]
local notation "V[" k "]" => C(unitInterval,E[k])

set_option maxHeartbeats 9700000 in
theorem indepFun_crossoverBrownianShearFiber_disjoint_increments (k : ℕ) {T : ℝ} (hT : 0≤T)
    (w : unitInterval→M[k]) {P : ProbabilityMeasure V[k]}
    (hWeak : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T w) atTop (𝓝 P))
    {s t u v : unitInterval} (hst : s≤t) (huv : u≤v) (htu : t≤u) :
    IndepFun (fun f : V[k] ↦ f t-f s) (fun f : V[k] ↦ f v-f u) (P:Measure V[k]) := by
  let F (f : V[k]) := f t-f s
  let G (f : V[k]) := f v-f u
  let J (f : V[k]) := (F f,G f)
  let Pm m := crossoverBrownianShearMeshFiberLaw k m T w
  have hF : Continuous F := (continuous_eval_const t).sub (continuous_eval_const s)
  have hG : Continuous G := (continuous_eval_const v).sub (continuous_eval_const u)
  have hJ : Continuous J := hF.prodMk hG
  have hInd (m : ℕ) : IndepFun F G (Pm m:Measure V[k]) := by
    let a (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
    let b (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
    let B (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (a j))ᴴ
    have hab (j : Fin (m+1)) : a j≤b j := by
      change (j.val:ℝ)/(m+1:ℝ)≤(j.succ.val:ℝ)/(m+1:ℝ)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)
    exact indepFun_crossoverBrownianMatrixMesh_disjoint_increments hT a b B hab hst huv htu
  have hMap (m : ℕ) : (Pm m).map J=((Pm m).map F).prod ((Pm m).map G) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
    exact (hInd m).map_prod_eq_prod_map_map hF.measurable.aemeasurable hG.measurable.aemeasurable
  have hFL := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak hF
  have hGL := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak hG
  have hPL := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hFL.prodMk_nhds hGL)
  have hJL := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWeak hJ
  have hEq := tendsto_nhds_unique (hJL.congr hMap) hPL
  apply (indepFun_iff_map_prod_eq_prod_map_map hF.measurable.aemeasurable hG.measurable.aemeasurable).mpr
  simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
    congrArg (fun p : ProbabilityMeasure (E[k]×E[k]) ↦ (p:Measure (E[k]×E[k]))) hEq

end NHBandPoisson
