module

public import NHBandPoisson.CrossoverFrozenFrameCoordinates

/-! A weak limit of the preceding triangular frame and the independent
new log diagonal gives the limit of the actual frozen weight paths. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "B" => C(unitInterval,ℝ)
local notation "I[" l "]" => RingIncrements (l+1)
local notation "U[" k "," l "]" => GinibreHermitianComponent k→I[l]

private theorem tendsto_crossoverTriangularWeightResampleLaw
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    {μ : ℕ→ProbabilityMeasure (X[k]×B)} {μ₀ : ProbabilityMeasure (X[k]×B)} (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    let G := crossoverTriangularShearWeightPath k
    let F (n : ℕ) (x : X[k]×B) := (crossoverPathResample (l n) (G x).1,crossoverPathResample (l n) (G x).2)
    Tendsto (fun n ↦ (μ n).map (F n)) atTop (𝓝 (μ₀.map G)) := by
  intro G F
  have hG : Continuous G := continuous_crossoverTriangularShearWeightPath k
  have hF (n : ℕ) : Measurable (F n) :=
    ((continuous_crossoverPathResample (l n)).comp hG.fst |>.prodMk
      ((continuous_crossoverPathResample (l n)).comp hG.snd)).measurable
  refine tendsto_probabilityMeasure_map_of_varying_readout hμ F hF G hG ?_
  intro ψ hψ x x₀ hx
  have hGx := hG.continuousAt.tendsto.comp hx
  have hlψ := hl.comp hψ
  have hFirst : Tendsto (fun n ↦ (G (x n)).1) atTop (𝓝 (G x₀).1) :=
    continuous_fst.continuousAt.tendsto.comp hGx
  have hSecond : Tendsto (fun n ↦ (G (x n)).2) atTop (𝓝 (G x₀).2) :=
    continuous_snd.continuousAt.tendsto.comp hGx
  exact (tendsto_crossoverPathResample_of_tendsto (l∘ψ) hlψ hFirst).prodMk_nhds
    (tendsto_crossoverPathResample_of_tendsto (l∘ψ) hlψ hSecond)

set_option maxHeartbeats 4800000 in
theorem tendsto_crossoverFrozenWeightPaths_of_leading_and_diagonal
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (μ : (n : ℕ)→ProbabilityMeasure U[k,l n]) (ν : (n : ℕ)→ProbabilityMeasure I[l n])
    {μ₀ : ProbabilityMeasure X[k]} {ν₀ : ProbabilityMeasure B}
    (hμ : Tendsto (fun n ↦ (μ n).map (crossoverClosedTangentStatePath k (l n))) atTop (𝓝 μ₀))
    (hν : Tendsto (fun n ↦ (ν n).map (ringIncrementPathReadout (l n+1) (1/2))) atTop (𝓝 ν₀)) :
    let ρ (n : ℕ) := ((μ n).prod (ν n)).map (crossoverFrozenOfLeadingAndDiagonal k (l n))
    Tendsto (fun n ↦ (ρ n).map (crossoverPositiveShearFrozenPaths k (l n))) atTop
      (𝓝 ((μ₀.prod ν₀).map (crossoverTriangularShearWeightPath k))) := by
  intro ρ
  let u (n : ℕ) := crossoverClosedTangentStatePath k (l n)
  let b (n : ℕ) := ringIncrementPathReadout (l n+1) (1/2)
  let σ (n : ℕ) := ((μ n).map (u n)).prod ((ν n).map (b n))
  have hσ : Tendsto σ atTop (𝓝 (μ₀.prod ν₀)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hμ.prodMk_nhds hν)
  have h := tendsto_crossoverTriangularWeightResampleLaw k l hl hσ
  dsimp only at h
  refine h.congr fun n ↦ ?_
  have hu := measurable_crossoverClosedTangentStatePath k (l n)
  have hb := (continuous_ringIncrementPathReadout (l n+1) (1/2)).measurable
  have hF := measurable_crossoverFrozenOfLeadingAndDiagonal k (l n)
  have hP := measurable_crossoverPositiveShearFrozenPaths k (l n)
  let G := crossoverTriangularShearWeightPath k
  let Z (p : X[k]×B) := (crossoverPathResample (l n) (G p).1,crossoverPathResample (l n) (G p).2)
  have hG := continuous_crossoverTriangularShearWeightPath k
  have hZ : Measurable Z :=
    (((continuous_crossoverPathResample (l n)).comp hG.fst).prodMk
      ((continuous_crossoverPathResample (l n)).comp hG.snd)).measurable
  have hProd : σ n=((μ n).prod (ν n)).map (Prod.map (u n) (b n)) :=
    ProbabilityMeasure.map_prod_map (μ n) (ν n) hu hb
  change (σ n).map Z=(ρ n).map (crossoverPositiveShearFrozenPaths k (l n))
  rw [hProd]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change (Measure.map Z (Measure.map (Prod.map (u n) (b n)) ↑((μ n).prod (ν n))))=
      Measure.map (crossoverPositiveShearFrozenPaths k (l n))
        (Measure.map (crossoverFrozenOfLeadingAndDiagonal k (l n)) ↑((μ n).prod (ν n)))
  rw [Measure.map_map hZ (hu.prodMap hb),Measure.map_map hP hF]
  congr 1
  funext x
  exact (crossoverPositiveShearFrozenPaths_of_leading_and_diagonal k (l n) x).symm

end NHBandPoisson
