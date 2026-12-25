module

public import NHBandPoisson.CrossoverCompactFreeHeatCubicLimit
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A fixed finite compact phase built from bounded measurable logs
is integrable under any finite law on the increments. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

set_option maxHeartbeats 10000000 in
theorem integrable_crossoverCompactLinearCubicPhase_of_bounded
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {k L : ℕ} (q W : ℝ) (z : X→Fin L→Matrix (Fin k) (Fin k) ℂ) (hz : Measurable z)
    {s : ℝ} (hs : 0≤s) (hB : ∀ x i,‖z x i‖≤s) :
    Integrable (fun x ↦ crossoverCompactLinearCubicPhase q W (z x)) μ := by
  let M := Matrix (Fin k) (Fin k) ℂ
  let S := Set.univ.pi (fun _ : Fin L ↦ Metric.closedBall (0:M) s)
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_closedBall (0:M) s
  have hS₀ : S.Nonempty := ⟨0,fun _ _ ↦ by simpa only [Pi.zero_apply,Metric.mem_closedBall,dist_self] using hs⟩
  let f := crossoverCompactLinearCubicPhase (k:=k) (L:=L) q W
  have hf : Continuous f := continuous_crossoverCompactLinearCubicPhase q W
  obtain ⟨y,hy,hMax⟩ := hS.exists_isMaxOn hS₀ hf.norm.continuousOn
  have hM : Measurable (f ∘ z) := (measurable_crossoverCompactLinearCubicPhase q W).comp hz
  refine (integrable_const ‖f y‖).mono' hM.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hx : z x∈S := fun i _ ↦ by simpa only [Metric.mem_closedBall,dist_zero_right] using hB x i
  exact hMax hx

end NHBandPoisson
