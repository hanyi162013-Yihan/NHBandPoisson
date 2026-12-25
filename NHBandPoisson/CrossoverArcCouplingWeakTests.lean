module

public import NHBandPoisson.CrossoverArcEulerCouplingRescale
public import NHBandPoisson.CrossoverArcSampledPathTests

/-! Weak path convergence also passes bounded tests of the ideal
determinant with a varying spectral coupling. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "PC" => C(unitInterval,ℂ)

theorem tendsto_integral_crossoverArcSampledPathBorder_varyingCoupling_test {X : Type*}
    [MetricSpace X] [SecondCountableTopology X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {r s : ℂ} (hrs : r*s≠0) {u v : ℕ→ℂ} (hu : Tendsto u atTop (𝓝 r))
    (hv : Tendsto v atTop (𝓝 s)) (d : ℝ) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    {μ : ℕ→ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X} (hμ : Tendsto μ atTop (𝓝 μ₀))
    (L : X→PC×PC) (hL : Continuous L) (ψ : ℂ→ᵇℂ) :
    Tendsto (fun n ↦ ∫ x,ψ (crossoverArcSampledPathBorder (u n) (v n) d (L x) (N n))
      ∂(μ n:Measure X)) atTop
      (𝓝 (∫ x,ψ (crossoverArcPathResponse r s d (L x)) ∂(μ₀:Measure X))) := by
  let g := ψ.compContinuous ⟨crossoverArcPathResponse r s d ∘ L,
    (continuous_crossoverArcPathResponse r s hrs d).comp hL⟩
  let F (n : ℕ) (x : X) := ψ (crossoverArcSampledPathBorder (u n) (v n) d (L x) (N n))
  have hF (n : ℕ) : Continuous (F n) :=
    ψ.continuous.comp ((continuous_crossoverArcSampledPathBorder (u n) (v n) d (N n)).comp hL)
  refine tendsto_integral_crossoverArc_varyingWeakTests hμ g F (fun n ↦ (hF n).measurable)
    (norm_nonneg ψ) (fun _ _ ↦ ψ.norm_coe_le_norm _) ?_
  intro K hK ε hε
  apply eventually_crossoverArc_uniformOn_compact_of_moving_paths g.continuous _ hK hε
  intro a x x₀ ha hx
  exact (ψ.continuous.tendsto _).comp
    (tendsto_crossoverArcSampledPathBorder_varyingCoupling hrs (hu.comp ha) (hv.comp ha)
      d (N ∘ a) (hN.comp ha) ((hL.tendsto x₀).comp hx))

end NHBandPoisson
