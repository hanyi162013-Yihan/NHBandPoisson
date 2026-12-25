module

public import NHBandPoisson.CrossoverRankOneQuadraticPathLimit
public import NHBandPoisson.CrossoverFrozenFrameCoordinates

/-! At rank one, the additive log bridge and its exponential converge
together. This is the initial state for the higher-rank recursion. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

local notation "B" => C(unitInterval,ℝ)
local notation "X" => C(unitInterval,Fin 1→ℝ)×C(unitInterval,Fin 1→Fin 1→ℂ)
local notation "U[" l "]" => GinibreHermitianComponent 1→RingIncrements (l+1)

def crossoverRankOneLogVector (b : B) : C(unitInterval,Fin 1→ℝ) :=
  ⟨fun t _ ↦ b t,continuous_pi fun _ ↦ b.continuous⟩

theorem continuous_crossoverRankOneLogVector : Continuous crossoverRankOneLogVector := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_pi fun _ ↦ continuous_fst.eval continuous_snd

theorem crossoverClosedTangentStatePath_rankOne (l : ℕ) (x : U[l]) :
    let b := ringIncrementPathReadout (l+1) (1/2) (x (.inl 0))
    crossoverClosedTangentStatePath 1 l x=
      (crossoverRankOneLogVector b,crossoverPathResample l (crossoverRankOnePositivePath b)) := by
  intro b
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    rfl
  · exact crossoverClosedTangentPrefixPath_rankOne l x

def crossoverQuadraticRankOneStateLaw (l : ℕ) (q W : ℝ) : ProbabilityMeasure X :=
  let μ := ginibreFrameQuadraticTangentMeasure 0 l q W
  ProbabilityMeasure.map (⟨μ,by rw [show μ=_ from ginibreFrameQuadraticTangentMeasure_rankOne q W]; infer_instance⟩ :
    ProbabilityMeasure U[l]) (crossoverClosedTangentStatePath 1 l)

set_option maxHeartbeats 6800000 in
theorem tendsto_crossoverQuadraticRankOneStateLaw
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let b (x : GinibreHermitianComponent 1→B) := (1/2:ℝ) • x (.inl 0)
    let G (x : B) := (crossoverRankOneLogVector x,crossoverRankOnePositivePath x)
    Tendsto (fun n ↦ crossoverQuadraticRankOneStateLaw (l n) (q n) (W n)) atTop
      (𝓝 (((crossoverHermitianComponentBridgeLaw 1 (3*τ/(2*(1-q₀)))).map b).map G)) := by
  intro b G
  let F (n : ℕ) (x : B) := (crossoverRankOneLogVector x,crossoverPathResample (l n) (crossoverRankOnePositivePath x))
  have hb : Continuous b := (continuous_apply (Sum.inl 0 : GinibreHermitianComponent 1)).const_smul (1/2:ℝ)
  have hG : Continuous G := continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath
  have hF (n : ℕ) : Measurable (F n) := (continuous_crossoverRankOneLogVector.prodMk
    ((continuous_crossoverPathResample (l n)).comp continuous_crossoverRankOnePositivePath)).measurable
  have hB := ((ProbabilityMeasure.continuous_map hb).tendsto _).comp
    (tendsto_crossoverAdditiveFramePathLaw 1 q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio)
  have H := tendsto_probabilityMeasure_map_of_varying_readout hB F hF G hG fun ψ hψ _ _ hx ↦
    (continuous_crossoverRankOneLogVector.continuousAt.tendsto.comp hx).prodMk_nhds
      (tendsto_crossoverPathResample_of_tendsto (l∘ψ) (hL.comp hψ)
        (continuous_crossoverRankOnePositivePath.continuousAt.tendsto.comp hx))
  refine H.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  let f (x : U[l n]) (i : GinibreHermitianComponent 1) := ringIncrementPathReadout (l n+1) 1 (x i)
  have hf : Measurable f := (continuous_pi fun i ↦ (continuous_ringIncrementPathReadout _ _).comp (continuous_apply i)).measurable
  change Measure.map (F n) (Measure.map b ((ginibrePositiveFrameTangentGaussian 1 (l n) (q n) (W n)).map f))=
    (ginibreFrameQuadraticTangentMeasure 0 (l n) (q n) (W n)).map (crossoverClosedTangentStatePath 1 (l n))
  rw [ginibreFrameQuadraticTangentMeasure_rankOne,Measure.map_map hb.measurable hf,
    Measure.map_map (hF n) (hb.measurable.comp hf)]
  congr 1
  funext x
  have hScale : b (f x)=ringIncrementPathReadout (l n+1) (1/2) (x (.inl 0)) := by
    ext t
    simp only [b,f,ContinuousMap.smul_apply,smul_eq_mul,ringIncrementPathReadout_apply,one_mul]
  simp only [Function.comp_apply,F,hScale,crossoverClosedTangentStatePath_rankOne]

end NHBandPoisson
