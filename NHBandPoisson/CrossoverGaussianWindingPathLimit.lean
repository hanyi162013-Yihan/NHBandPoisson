module

public import NHBandPoisson.CrossoverScalarFrameLimit
public import NHBandPoisson.CyclicGaussianBridgeVaryingEnergy

/-! The unscaled angular Gaussian reference in a fixed winding
sector converges to a Brownian bridge with the specified linear
winding path added. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)

def crossoverWindingPath (m : ℤ) : P :=
  (2*Real.pi*(m:ℝ)) • (⟨Subtype.val,continuous_subtype_val⟩ : P)

theorem tendsto_crossoverGaussianWindingPathLaw
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n, 0≤q n) (hBulk : ∀ n, q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) (m : ℤ) :
    Tendsto (fun n ↦ (quadraticRingInterpolatedPathLaw (q n) (W n) (l n+1)).map
      (fun f : P ↦ Real.sqrt ((l n+1:ℝ)/W n) • f+crossoverWindingPath m)) atTop
      (𝓝 ((crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))).map
        (fun f : P ↦ f+crossoverWindingPath m))) := by
  let c := fun n ↦ Real.sqrt ((l n+1:ℝ)/W n)
  let b := crossoverWindingPath m
  let Q := quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀'
  have hG := tendsto_quadraticRingInterpolatedPathLaw_bridge_of_varyingEnergy
    q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW
  have hc : Tendsto c atTop (𝓝 (Real.sqrt τ)) := Real.continuous_sqrt.continuousAt.tendsto.comp hRatio
  have hContinuous := continuous_probabilityMeasure_map_of_joint_continuous
    (T:=fun p : ℝ×P ↦ p.1 • p.2+b) ((continuous_fst.smul continuous_snd).add_const b)
  have h := hContinuous.continuousAt.tendsto.comp (hc.prodMk_nhds hG)
  have he : (Q.map (fun f : P ↦ Real.sqrt τ • f+b))=
      (crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))).map (fun f : P ↦ f+b) := by
    rw [← map_quadraticRingBrownianBridgePathLaw_crossoverTime hq₀ hq₀' hτ]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hAdd : Measurable (fun f : P ↦ f+b) := (continuous_id.add_const b).measurable
    have hSmul : Measurable (fun f : P ↦ Real.sqrt τ • f) :=
      (continuous_id.const_smul (Real.sqrt τ)).measurable
    exact (Measure.map_map hAdd hSmul).symm
  rw [← he]
  exact h

end NHBandPoisson
