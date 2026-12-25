module

public import NHBandPoisson.CrossoverConeBridgeConditioningKernel
public import NHBandPoisson.CrossoverConeActualMarkovJoint

/-! Free paths conditioned on shrinking endpoint neighborhoods converge
weakly to the pinned Cholesky bridge. The same conditioning applies
after the cone path readout. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => C(unitInterval,M[k])
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

private theorem tendsto_probabilityMeasure_of_ae_shrinking_support {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (Q : ℕ → ProbabilityMeasure E) (p : E)
    (hs : ∀ δ>0, ∀ᶠ n in atTop, ∀ᵐ x ∂(Q n : Measure E), dist x p < δ) :
    Tendsto Q atTop (𝓝 (diracProba p)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  rw [show (diracProba p : Measure E) = Measure.dirac p from rfl,integral_dirac]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp
    (g.continuous.continuousAt (x := p)) (ε/2) (by positivity)
  filter_upwards [hs δ hδ] with n hn
  have hB : ∀ᵐ x ∂(Q n : Measure E), ‖g x-g p‖ ≤ ε/2 :=
    hn.mono fun x hx ↦ by simpa only [Real.dist_eq,Real.norm_eq_abs] using (hg hx).le
  have hI : Integrable (fun x : E ↦ g x) (Q n : Measure E) := g.integrable _
  have H := norm_integral_le_of_norm_le_const (μ := (Q n : Measure E)) hB
  rw [integral_sub hI (integrable_const _),integral_const,probReal_univ,one_smul] at H
  rw [dist_eq_norm]
  exact H.trans_lt (by linarith)

set_option maxHeartbeats 2400000 in
theorem tendsto_crossoverFreeCholeskyState_condition_terminalWindows {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) (p : Y[k]) (s : ℕ → Set Y[k])
    (hS : ∀ n, MeasurableSet (s n))
    (hPos : ∀ n, (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k]) (s n) ≠ 0)
    (hShrink : ∀ δ>0, ∀ᶠ n in atTop, s n ⊆ Metric.ball p δ) :
    let h (n : ℕ) := (measure_crossoverFreeCholeskyState_coneTerminalWindow hT v k (hS n)).symm ▸ hPos n
    Tendsto (fun n ↦ crossoverConditionalProbability (crossoverFreeCholeskyState hT v k)
      (crossoverCholeskyConeTerminalWindow k (s n)) (h n)) atTop
      (𝓝 (crossoverCholeskyEndpointBridge hT v k p)) := by
  intro h
  let ν := crossoverCholeskyEndpointMarginal hT v k
  let Q (n : ℕ) := crossoverConditionalProbability ν (s n) (hPos n)
  let B := crossoverCholeskyEndpointBridgeKernel hT v k
  have hQ : Tendsto Q atTop (𝓝 (diracProba p)) := by
    apply tendsto_probabilityMeasure_of_ae_shrinking_support
    intro δ hδ
    filter_upwards [hShrink δ hδ] with n hn
    have hS (n : ℕ) : ∀ᵐ y ∂(Q n : Measure Y[k]), y∈s n := by
      change ∀ᵐ y ∂((ν : Measure Y[k]) (s n))⁻¹ • (ν : Measure Y[k]).restrict (s n), y∈s n
      exact Measure.ae_smul_measure (ae_restrict_mem (hS n)) _
    exact (hS n).mono fun y hy ↦ hn hy
  have hC : Continuous (probabilityMeasureComposeKernel B) :=
    continuous_probabilityMeasureComposeKernel_of_continuous (crossoverCholeskyEndpointBridge hT v k)
      (continuous_crossoverCholeskyEndpointBridge hT v k)
  have hD : probabilityMeasureComposeKernel B (diracProba p) = crossoverCholeskyEndpointBridge hT v k p := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Measure.dirac p).bind B = (crossoverCholeskyEndpointBridge hT v k p : Measure X[k+1])
    rw [Measure.dirac_bind B.measurable]
    rfl
  have H := (hC.tendsto (diracProba p)).comp hQ
  rw [hD] at H
  exact H.congr fun n ↦ (crossoverConditionalProbability_coneTerminalWindow hT v k (hS n) (hPos n)).symm

theorem tendsto_crossoverFreeCholeskyState_condition_endpointBall {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) (p : Y[k]) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hR : ∀ n, 0<r n) :
    let s n := Metric.ball p (r n)
    let hPos (n : ℕ) := (crossoverCholeskyEndpointMarginal_pos_open hT v k
      Metric.isOpen_ball ⟨p,Metric.mem_ball_self (hR n)⟩).ne'
    let h (n : ℕ) := (measure_crossoverFreeCholeskyState_coneTerminalWindow hT v k
      (s := s n) Metric.isOpen_ball.measurableSet).symm ▸ hPos n
    Tendsto (fun n ↦ crossoverConditionalProbability (crossoverFreeCholeskyState hT v k)
      (crossoverCholeskyConeTerminalWindow k (s n)) (h n)) atTop
      (𝓝 (crossoverCholeskyEndpointBridge hT v k p)) := by
  intro s hPos h
  apply tendsto_crossoverFreeCholeskyState_condition_terminalWindows hT v k p s
    (fun _ ↦ Metric.isOpen_ball.measurableSet) hPos
  intro δ hδ
  filter_upwards [hr.eventually_lt_const hδ] with n hn
  exact Metric.ball_subset_ball hn.le

end NHBandPoisson
