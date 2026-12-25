module

public import NHBandPoisson.CrossoverFrameWickFilteredOpenPathProduct
public import NHBandPoisson.CrossoverDriverWickActionFreeGridLimit

/-! In the recursive driver coupling, the positive Wick action converges
jointly with the full free physical paths, with independent limits. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "P[" k "]" => K[k] → C(unitInterval,ℝ)

def crossoverFreeFrameOpenPath {k n : ℕ} (s : ℝ) (y : Fin (n+1) → HermitianMatrixCoordinates k) :
    GinibreHermitianComponent k → C(unitInterval,ℝ) :=
  fun a ↦ quadraticOpenInterpolatedPath n s (crossoverFrameGaussianComponents y a)

theorem measurable_crossoverFreeFrameOpenPath {k n : ℕ} (s : ℝ) :
    Measurable (crossoverFreeFrameOpenPath (k := k) (n := n) s) := by
  apply measurable_pi_iff.mpr
  intro a
  exact (quadraticOpenInterpolatedPath n s).continuous.measurable.comp
    ((measurable_pi_apply a).comp (measurable_crossoverFrameGaussianComponents k (n+1)))

def crossoverDriverWickActionWithFreeOpenPath {n k : ℕ}
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (q W : ℝ)
    (p : CrossoverHierarchicalFrameDrivers n (k+1)) : ℝ × P[k] :=
  let y := crossoverStandardizedFreeDriverFrame K (Real.sqrt W) p
  let x := (crossoverHierarchicalFrameDriverReadout K (k+1) p).2
  ((Real.sqrt W)⁻¹ * (crossoverFrameCubicWickScore q (crossoverCubicAdjacentCovariance q (n+1)) y).re,
   crossoverFreeFrameOpenPath 1 x)

theorem measurable_crossoverDriverWickActionWithFreeOpenPath {n k : ℕ}
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (q W : ℝ) :
    Measurable (crossoverDriverWickActionWithFreeOpenPath (k := k) K q W) :=
  ((Complex.continuous_re.measurable.comp ((measurable_crossoverFrameCubicWickScore q _).comp
    (measurable_crossoverStandardizedFreeDriverFrame K _))).const_mul _).prodMk
    ((measurable_crossoverFreeFrameOpenPath 1).comp
      (measurable_snd.comp (measurable_crossoverHierarchicalFrameDriverReadout K (k+1))))

theorem map_crossoverDriverWickActionWithFreeOpenPath {n k : ℕ} {q W δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (hn : 1≤n) :
    (crossoverHierarchicalFrameDriverProbability n q W (k+1)).map
      (crossoverDriverWickActionWithFreeOpenPath (ginibreCyclicComplexRowCovariance n q W) q W) =
    (crossoverChannelGaussianProbability K[k] (n+1)).map (crossoverFrameWickActionWithOpenPath q W) := by
  classical
  let D := crossoverDriverWickActionWithFreeOpenPath (k := k)
    (ginibreCyclicComplexRowCovariance n q W) q W
  let F := crossoverFrameWickActionWithOpenPath (k := k) (l := n) q W
  let P := (crossoverHierarchicalFrameDriverProbability n q W (k+1)).map D
  let Q := (crossoverChannelGaussianProbability K[k] (n+1)).map F
  let E (d : ℕ) := crossoverOpenPathGridEval (I := K[k]) (unitDyadicGrid d)
  let J (d : ℕ) (v : Fin (2^d+1) → K[k] → ℝ) (a : K[k]) :=
    unitDyadicGridInterpolateCLM d (fun j ↦ v j a)
  have hE (d : ℕ) : Measurable (E d) := (continuous_crossoverOpenPathGridEval _).measurable
  have hJ (d : ℕ) : Measurable (J d) := (continuous_pi fun a ↦
    (unitDyadicGridInterpolateCLM d).continuous.comp (continuous_pi fun j ↦
      (continuous_apply a).comp (continuous_apply j))).measurable
  have hClose (f : P[k]) : Tendsto (fun d ↦ J d (E d f)) atTop (𝓝 f) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_unitDyadicGridInterpolateCLM_eval (f a)
  have hD : Measurable D := measurable_crossoverDriverWickActionWithFreeOpenPath _ _ _
  have hF : Measurable F := by
    unfold F crossoverFrameWickActionWithOpenPath
    let L := n + 1
    let B := crossoverCubicWickTerms k (Finset.range L)
    have he : crossoverNormalizedChannelWickSumOn (L := L) B crossoverCubicWickLag crossoverCubicWickLabel
        (crossoverCubicWickCoefficient q (crossoverScalarARWeight q L)) Finset.univ =
        crossoverNormalizedFrameWickSum (k := k) q (crossoverScalarARWeight q L) L :=
      funext (crossoverNormalizedChannelWickSumOn_frame _ _ _ _)
    change Measurable (fun x : Fin L × K[k] → ℝ ↦
      (Real.sqrt ((L:ℝ)/W) * crossoverNormalizedFrameWickSum q (crossoverScalarARWeight q L) L x,
        Real.sqrt ((L:ℝ)/W) • crossoverChannelFilteredOpenPath n q x))
    rw [← he]
    exact ((measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _).const_mul _).prodMk
      ((continuous_const_smul _).measurable.comp (measurable_crossoverChannelFilteredOpenPath _ _))
  apply eq_of_marked_path_readouts P Q E J hE hJ hClose
  intro d
  apply ProbabilityMeasure.toMeasure_injective
  simp only [P, Q, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_id.prodMap (hE d)) hD,
    Measure.map_map (measurable_id.prodMap (hE d)) hF]
  exact map_crossoverDriverWickActionWithFreeOpenGrid hq hδ hδ' hBulk hW hn (unitDyadicGrid d)

theorem exists_tendsto_crossoverDriverWickActionWithFreeOpenPath_with_variance (k : ℕ)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0<W n)
    (hRatio : Tendsto (fun n ↦ ((l n+1 : ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let μ n := crossoverHierarchicalFrameDriverProbability (l n) (q n) (W n) (k+1)
    let K n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
    let Q := crossoverUnitBrownianOpenPathProductLaw K[k]
    ∃ σ : ℝ≥0, (σ:ℝ)=crossoverPositiveWickVariance k q₀ ∧
      Tendsto (fun n ↦ (μ n).map (crossoverDriverWickActionWithFreeOpenPath (K n) (q n) (W n)))
      atTop (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod
        (Q.map (fun x : P[k] ↦ (Real.sqrt τ * crossoverOpenGaussianScale q₀) • x)))) := by
  intro μ K Q
  obtain ⟨σ,hVariance,h⟩ := exists_tendsto_crossoverFrameWickActionWithOpenPath_with_variance k hδ hδ' h₀ h₀'
    q hq hBulk l hl W hRatio
  refine ⟨σ,hVariance,h.congr' ?_⟩
  filter_upwards [hBulk, hl.eventually_ge_atTop 1] with n hB hn
  exact (map_crossoverDriverWickActionWithFreeOpenPath hB.1 hδ hδ' hB.2 (hW n) hn).symm

theorem exists_tendsto_crossoverDriverWickActionWithFreeOpenPath (k : ℕ)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0<W n)
    (hRatio : Tendsto (fun n ↦ ((l n+1 : ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let μ n := crossoverHierarchicalFrameDriverProbability (l n) (q n) (W n) (k+1)
    let K n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
    let Q := crossoverUnitBrownianOpenPathProductLaw K[k]
    ∃ σ : ℝ≥0, Tendsto (fun n ↦ (μ n).map (crossoverDriverWickActionWithFreeOpenPath (K n) (q n) (W n)))
      atTop (𝓝 (((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x)).prod
        (Q.map (fun x : P[k] ↦ (Real.sqrt τ * crossoverOpenGaussianScale q₀) • x)))) := by
  intro μ K Q
  obtain ⟨σ,_,h⟩ := exists_tendsto_crossoverDriverWickActionWithFreeOpenPath_with_variance k hδ hδ' h₀ h₀' q hq hBulk l hl W hW hRatio
  exact ⟨σ,h⟩

end NHBandPoisson
