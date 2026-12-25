module

public import NHBandPoisson.CrossoverShearFiberLaws
public import NHBandPoisson.CrossoverContinuousShearMoments

/-! Compact sets of preceding-layer paths give uniform fourth moments
for the free row and its limiting fiber law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))

set_option maxHeartbeats 4250000 in
theorem exists_crossoverCyclicComplexShear_fiber_fourth_le (k : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ C>0,∀ {l : ℕ} {q W M H : ℝ},0≤q → q≤1-δ → 0<W →
      0≤M → (l+1:ℝ)/W≤H →
      ∀ (w : unitInterval→M[k]),(∀ u,‖w u‖≤M) →
      let P := crossoverCyclicComplexShearFiberLaw k l q W w
      Integrable (fun y : V[k] ↦ ‖y‖^4) (P:Measure V[k]) ∧
        (∫ y : V[k],‖y‖^4 ∂(P:Measure V[k]))≤C*(M^2*H+1)^2 := by
  obtain ⟨C,hC,G⟩ := exists_crossoverCyclicComplexShear_path_fourth_le k hδ
  refine ⟨C,hC,?_⟩
  intro l q W M H hq hBulk hW hM hH w hw P
  let b (i : Fin (l+1)) := w (crossoverGridEndpoint l i.castSucc)
  let T := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (b i)ᴴ)
  let μ := multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k l q W)
  have hP : (P:Measure V[k])=μ.map T := rfl
  have hObs : Measurable (fun y : V[k] ↦ ‖y‖^4) :=
    (show Continuous (fun y : V[k] ↦ ‖y‖^4) from continuous_norm.pow 4).measurable
  obtain ⟨hI,hM₄⟩ := G hq hBulk hW hM hH b (fun i ↦ hw _)
  rw [hP,integral_map T.continuous.measurable.aemeasurable hObs.aestronglyMeasurable,
    integrable_map_measure hObs.aestronglyMeasurable T.continuous.measurable.aemeasurable]
  exact ⟨hI,hM₄⟩

theorem exists_crossoverWeightNorm_bound_on_compact
    {X : Type*} [TopologicalSpace X] (k : ℕ) {K : Set X} (hK : IsCompact K)
    (w : X×unitInterval→M[k]) (hw : Continuous w) :
    ∃ M≥0,∀ x∈K,∀ u,‖w (x,u)‖≤M := by
  have hImage := (hK.prod isCompact_univ).image hw.norm
  obtain ⟨b,hb⟩ := hImage.bddAbove
  refine ⟨max 0 b,le_max_left _ _,fun x hx u ↦ ?_⟩
  exact (hb (mem_image_of_mem _ ⟨hx,mem_univ _⟩)).trans (le_max_right _ _)

theorem eventually_crossoverCyclicComplexShear_fiber_fourth_on_compact
    {X : Type*} [TopologicalSpace X] (k : ℕ) {δ : ℝ} (hδ : 0<δ)
    {K : Set X} (hK : IsCompact K) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (l : ℕ→ℕ) (q W : ℕ→ℝ) (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hW : ∀ n,0<W n)
    {H : ℝ} (hH : ∀ᶠ n in atTop,(l n+1:ℝ)/W n≤H) :
    ∃ B : ℝ,∀ᶠ n in atTop,∀ x∈K,
      let P := crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun u ↦ w (x,u))
      Integrable (fun y : V[k] ↦ ‖y‖^4) (P:Measure V[k]) ∧
        (∫ y : V[k],‖y‖^4 ∂(P:Measure V[k]))≤B := by
  obtain ⟨M,hM,hBound⟩ := exists_crossoverWeightNorm_bound_on_compact k hK w hw
  obtain ⟨C,_,G⟩ := exists_crossoverCyclicComplexShear_fiber_fourth_le k hδ
  exact ⟨C*(M^2*H+1)^2,hH.mono fun n hn x hx ↦
    G (hq n) (hBulk n) (hW n) hM hn (fun u ↦ w (x,u)) (hBound x hx)⟩

end NHBandPoisson
