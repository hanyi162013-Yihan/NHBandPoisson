module

public import NHBandPoisson.CrossoverConeBridgeConditioningLimit

/-! The cone bridge from the identity to itself is the weak limit of
free cone paths conditioned to end in ambient matrix balls about the identity. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => C(unitInterval,M[k])
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

def crossoverConeReturnBallEvent (k : ℕ) (r : ℝ) : Set P[k+1] :=
  (fun f : P[k+1] ↦ f 1) ⁻¹' Metric.ball (1:M[k+1]) r

theorem measurableSet_crossoverConeReturnBallEvent (k : ℕ) (r : ℝ) :
    MeasurableSet (crossoverConeReturnBallEvent k r) :=
  (Metric.isOpen_ball.preimage (continuous_eval_const (1:unitInterval))).measurableSet

def crossoverConeReturnBallEndpointChart (k : ℕ) (r : ℝ) : Set Y[k] :=
  crossoverPositiveConeChartMap k ⁻¹' Metric.ball (1:M[k+1]) r

theorem isOpen_crossoverConeReturnBallEndpointChart (k : ℕ) (r : ℝ) :
    IsOpen (crossoverConeReturnBallEndpointChart k r) :=
  Metric.isOpen_ball.preimage ((continuous_crossoverConeFromCholeskyTerminalState (k+1)).comp
    (continuous_crossoverCholeskyStateFromEndpoints k))

private theorem crossoverPositiveConeChartMap_zero (k : ℕ) :
    crossoverPositiveConeChartMap k (crossoverCholeskyEndpointZero k) = 1 := by
  unfold crossoverPositiveConeChartMap
  rw [Function.comp_apply,crossoverCholeskyStateFromEndpoints_zero,crossoverConeFromCholeskyTerminalState_zero]

private theorem preimage_crossoverCholeskyConeReadout_returnBall (k : ℕ) (r : ℝ) :
    crossoverCholeskyConeReadout (k+1) ⁻¹' crossoverConeReturnBallEvent k r =
      crossoverCholeskyConeTerminalWindow k (crossoverConeReturnBallEndpointChart k r) := by
  let H := crossoverPositiveConeChartMap k
  let F (x : X[k+1]) := crossoverCholeskyConeReadout (k+1) x 1
  ext x
  change F x ∈ Metric.ball (1:M[k+1]) r ↔ F x ∈ H '' (H ⁻¹' Metric.ball (1:M[k+1]) r)
  constructor
  · intro hx
    have hQ : F x ∈ Set.range H := by
      unfold H
      rw [range_crossoverPositiveConeChartMap]
      exact posDef_crossoverCholeskyConeReadout (k+1) x 1
    obtain ⟨y,hy⟩ := hQ
    refine ⟨y,?_ ,hy⟩
    change H y ∈ Metric.ball (1:M[k+1]) r
    rwa [hy]
  · rintro ⟨y,hy,hEq⟩
    rw [← hEq]
    exact hy

theorem measure_crossoverFreeWeylConePathLaw_returnBallEvent {T : ℝ} (hT : 0<T)
    (k : ℕ) (r : ℝ) :
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    (crossoverFreeWeylConePathLaw hT k : Measure P[k+1]) (crossoverConeReturnBallEvent k r) =
      (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k]) (crossoverConeReturnBallEndpointChart k r) := by
  intro v
  unfold crossoverFreeWeylConePathLaw crossoverFreeWeylCholeskyState
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply
    (continuous_crossoverCholeskyConeReadout (k+1)).measurable (measurableSet_crossoverConeReturnBallEvent k r),
    preimage_crossoverCholeskyConeReadout_returnBall]
  exact measure_crossoverFreeCholeskyState_coneTerminalWindow hT v k
    (isOpen_crossoverConeReturnBallEndpointChart k r).measurableSet

theorem measure_crossoverFreeWeylConePathLaw_returnBallEvent_ne_zero {T : ℝ}
    (hT : 0<T) (k : ℕ) {r : ℝ} (hr : 0<r) :
    (crossoverFreeWeylConePathLaw hT k : Measure P[k+1]) (crossoverConeReturnBallEvent k r) ≠ 0 := by
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  have hP : crossoverCholeskyEndpointZero k ∈ crossoverConeReturnBallEndpointChart k r := by
    change crossoverPositiveConeChartMap k (crossoverCholeskyEndpointZero k) ∈ Metric.ball (1:M[k+1]) r
    rw [crossoverPositiveConeChartMap_zero]
    exact Metric.mem_ball_self hr
  rw [measure_crossoverFreeWeylConePathLaw_returnBallEvent hT k r]
  exact (crossoverCholeskyEndpointMarginal_pos_open hT v k
    (isOpen_crossoverConeReturnBallEndpointChart k r) ⟨_,hP⟩).ne'

private theorem crossoverConditionalProbability_map_of_measurable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (P₀ : ProbabilityMeasure X)
    {f : X → Y} (hf : Measurable f) {s : Set Y} (hs : MeasurableSet s)
    (hP : (P₀.map f : Measure Y) s ≠ 0) :
    let h := by
      simpa only [ProbabilityMeasure.toMeasure_map,Measure.map_apply hf hs] using hP
    crossoverConditionalProbability (P₀.map f) s hP =
      (crossoverConditionalProbability P₀ (f ⁻¹' s) h).map f := by
  intro h
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change ((P₀.map f : Measure Y) s)⁻¹ • (P₀.map f : Measure Y).restrict s =
    ((((P₀ : Measure X) (f ⁻¹' s))⁻¹ • (P₀ : Measure X).restrict (f ⁻¹' s)).map f)
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hf hs,Measure.restrict_map hf hs,
    Measure.map_smul _ hf.aemeasurable]

set_option maxHeartbeats 2700000 in
theorem tendsto_crossoverFreeWeylConePathLaw_condition_returnBall {T : ℝ}
    (hT : 0<T) (k : ℕ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hR : ∀ n, 0<r n) :
    Tendsto (fun n ↦ crossoverConditionalProbability (crossoverFreeWeylConePathLaw hT k)
      (crossoverConeReturnBallEvent k (r n))
      (measure_crossoverFreeWeylConePathLaw_returnBallEvent_ne_zero hT k (hR n))) atTop
      (𝓝 (crossoverPinnedWeylConeBridgeLaw hT k)) := by
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let p := crossoverCholeskyEndpointZero k
  let s (n : ℕ) := crossoverConeReturnBallEndpointChart k (r n)
  let H := crossoverPositiveConeChartMap k
  let e := crossoverPositiveConeCholeskyHomeomorph k
  have hS (n : ℕ) : MeasurableSet (s n) := (isOpen_crossoverConeReturnBallEndpointChart k (r n)).measurableSet
  have hPos (n : ℕ) : (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k]) (s n) ≠ 0 := by
    have h := measure_crossoverFreeWeylConePathLaw_returnBallEvent_ne_zero hT k (hR n)
    rwa [measure_crossoverFreeWeylConePathLaw_returnBallEvent hT k (r n)] at h
  have hChart (q : Y[k]) : (e q).val = H q := by
    change (crossoverPositiveConeCholeskyChart k q).val = H q
    rw [crossoverPositiveConeCholeskyChart_val]
    exact (crossoverConeFromCholeskyStateFromEndpoints_eq_gram k q).symm
  have h₀ : H p = 1 := crossoverPositiveConeChartMap_zero k
  have hShrink (δ : ℝ) (hδ : 0<δ) : ∀ᶠ n in atTop, s n ⊆ Metric.ball p δ := by
    obtain ⟨ε,hε,hE⟩ := Metric.continuousAt_iff.mp (e.symm.continuous.continuousAt (x := e p)) δ hδ
    filter_upwards [hr.eventually_lt_const hε] with n hn
    intro q hq
    have hQ : dist (e q) (e p) < ε := by
      change dist (e q).val (e p).val < ε
      rw [hChart,hChart,h₀]
      exact (show dist (H q) (1:M[k+1]) < r n from hq).trans hn
    simpa only [Homeomorph.symm_apply_apply,Metric.mem_ball] using hE hQ
  have hL := tendsto_crossoverFreeCholeskyState_condition_terminalWindows hT v k p s hS hPos hShrink
  let f := crossoverCholeskyConeReadout (k+1)
  have hf := continuous_crossoverCholeskyConeReadout (k+1)
  have hLim := ((ProbabilityMeasure.continuous_map hf).tendsto
    (crossoverCholeskyEndpointBridge hT v k p)).comp hL
  rw [← crossoverPinnedWeylConeBridgeLaw_eq_endpointBridge hT v k] at hLim
  refine hLim.congr fun n ↦ ?_
  have h := crossoverConditionalProbability_map_of_measurable (crossoverFreeCholeskyState hT v k)
    hf.measurable (measurableSet_crossoverConeReturnBallEvent k (r n))
    (measure_crossoverFreeWeylConePathLaw_returnBallEvent_ne_zero hT k (hR n))
  have h' := congrArg (fun Q : ProbabilityMeasure P[k+1] ↦ (Q : Measure P[k+1])) h
  let μ := (crossoverFreeCholeskyState hT v k : Measure X[k+1])
  let ν := (crossoverFreeWeylConePathLaw hT k : Measure P[k+1])
  let S := crossoverConeReturnBallEvent k (r n)
  let A := crossoverCholeskyConeTerminalWindow k (s n)
  let B := f ⁻¹' S
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map f (cond μ A) = cond ν S
  change cond ν S = Measure.map f (cond μ B) at h'
  have hEq : B = A := preimage_crossoverCholeskyConeReadout_returnBall k (r n)
  rw [hEq] at h'
  exact h'.symm

end NHBandPoisson
