module

public import NHBandPoisson.CrossoverQuadraticArrayProposal
public import NHBandPoisson.CrossoverRankOneQuadraticStateLimit

/-! Each additional log diagonal is an independent scalar bridge.
The rank-one finite path measure already has mass one. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "B" => C(unitInterval,ℝ)

set_option maxHeartbeats 4900000 in
theorem crossoverQuadraticDiagonalReadout_eq_additive (l : ℕ) (q W : ℝ) :
    (crossoverQuadraticDiagonalLaw l q W).map (ringIncrementPathReadout (l+1) (1/2))=
      (crossoverAdditiveFramePathLaw 1 l q W).map
        (fun x : GinibreHermitianComponent 1→B ↦ (1/2:ℝ) • x (.inl 0)) := by
  let I := GinibreHermitianComponent 1
  let d : I := .inl 0
  let ρ := (crossoverQuadraticDiagonalLaw l q W : Measure (RingIncrements (l+1)))
  let F (x : I→RingIncrements (l+1)) (i : I) := ringIncrementPathReadout (l+1) 1 (x i)
  let G (x : I→B) := (1/2:ℝ) • x d
  let H := ringIncrementPathReadout (l+1) (1/2)
  have hF : Measurable F := measurable_pi_iff.mpr fun i ↦
    (continuous_ringIncrementPathReadout (l+1) 1).measurable.comp (measurable_pi_apply i)
  have hG : Measurable G := ((continuous_apply d).const_smul (1/2:ℝ)).measurable
  have hH : Measurable H := (continuous_ringIncrementPathReadout (l+1) (1/2)).measurable
  have he : G∘F=H∘fun x : I→RingIncrements (l+1) ↦ x d := by
    funext x
    ext t
    simp only [G,F,H,Function.comp_apply,ContinuousMap.smul_apply,smul_eq_mul,ringIncrementPathReadout_apply,one_mul]
  apply ProbabilityMeasure.toMeasure_injective
  change ρ.map H=((Measure.pi (fun _ : I ↦ ρ)).map F).map G
  rw [Measure.map_map hG hF,he,← Measure.map_map hH (measurable_pi_apply d),
    (measurePreserving_eval (μ:=fun _ : I ↦ ρ) d).map_eq]

theorem tendsto_crossoverQuadraticDiagonalReadout
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ (crossoverQuadraticDiagonalLaw (l n) (q n) (W n)).map
      (ringIncrementPathReadout (l n+1) (1/2))) atTop
      (𝓝 ((crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))).map (fun b : B ↦ (1/2:ℝ) • b))) := by
  let I := GinibreHermitianComponent 1
  let d : I := .inl 0
  let P := crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀)))
  let G (x : I→B) := (1/2:ℝ) • x d
  let H (x : B) := (1/2:ℝ) • x
  have hH : Continuous H := continuous_id.const_smul (1/2:ℝ)
  have hG : Continuous G := (continuous_apply d).const_smul (1/2:ℝ)
  have h := ((ProbabilityMeasure.continuous_map hG).tendsto _).comp
    (tendsto_crossoverAdditiveFramePathLaw 1 q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio)
  have he : (crossoverHermitianComponentBridgeLaw 1 (3*τ/(2*(1-q₀)))).map G=P.map H := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Measure.pi (fun _ : I ↦ (P:Measure B))).map G=(P:Measure B).map H
    rw [show G=H∘fun x : I→B ↦ x d from rfl,← Measure.map_map hH.measurable (measurable_pi_apply d),
      (measurePreserving_eval (μ:=fun _ : I ↦ (P:Measure B)) d).map_eq]
  rw [he] at h
  exact h.congr fun n ↦ (crossoverQuadraticDiagonalReadout_eq_additive (l n) (q n) (W n)).symm

theorem crossoverQuadraticFramePathMeasure_rankOne (l : ℕ) (q W : ℝ)
    (h : ginibreFrameQuadraticTangentMeasure 0 l q W univ<⊤) :
    crossoverQuadraticFramePathMeasure 0 l q W h=(crossoverQuadraticRankOneStateLaw l q W).toFiniteMeasure :=
  rfl

end NHBandPoisson
