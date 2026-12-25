module

public import NHBandPoisson.CrossoverScalarCubicActionPathLimit

/-! The two independent physical references have a joint law
with one cubic score and one pinned path for each field. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverRankOneCubicPathReadout {l : ℕ} (q W : ℝ) (m : ℤ) (x : Fin (l+1) → ℝ) : ℝ × P :=
  (crossoverRankOneReferenceCubicAction q W (crossoverRankOneWindingMean (l+1) m) x,
   crossoverRankOneScalarReferencePath q W x+crossoverWindingPath m)

theorem measurable_crossoverRankOneCubicPathReadout {l : ℕ} (q W : ℝ) (m : ℤ) :
    Measurable (crossoverRankOneCubicPathReadout (l:=l) q W m) := by
  unfold crossoverRankOneCubicPathReadout
  refine Measurable.prodMk ?_ ((continuous_crossoverRankOneScalarReferencePath q W).add_const _).measurable
  unfold crossoverRankOneReferenceCubicAction crossoverScalarActionCubic crossoverRankOneScalarReference
    crossoverRankOneReferenceIncrement crossoverFilteredInnovation
  fun_prop

theorem tendsto_crossoverRankOneCubicPairedPath_productLaw
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : ℕ → Icc (0:ℝ) (1-δ)) (q₀ : Icc (0:ℝ) (1-δ)) (hq : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0<W n) (hτ : 0≤τ)
    (hRatio : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (m₁ m₂ : ℤ) :
    let ν n := crossoverGaussianBlockProbability (l n+1)
    let G := (zeroMeanGaussianLaw (crossoverScalarCubicVariance hδ hδ₁ q₀)).map
      (fun x : ℝ ↦ Real.sqrt τ*x)
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-(q₀:ℝ))))
    let B₁ := B.map (fun f : P ↦ f+crossoverWindingPath m₁)
    let B₂ := B.map (fun f : P ↦ f+crossoverWindingPath m₂)
    Tendsto (fun n ↦ ((ν n).prod (ν n)).map (Prod.map
      (crossoverRankOneCubicPathReadout (q n:ℝ) (W n) m₁)
      (crossoverRankOneCubicPathReadout (q n:ℝ) (W n) m₂))) atTop
      (𝓝 ((G.prod B₁).prod (G.prod B₂))) := by
  intro ν G B B₁ B₂
  have h₁ := tendsto_crossoverRankOneReferenceCubicAction_pinnedPath_productLaw hδ hδ₁
    q q₀ hq l hl W hW hτ hRatio m₁
  have h₂ := tendsto_crossoverRankOneReferenceCubicAction_pinnedPath_productLaw hδ hδ₁
    q q₀ hq l hl W hW hτ hRatio m₂
  have h := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (h₁.prodMk_nhds h₂)
  refine h.congr fun n ↦ ?_
  change ((ν n).map (crossoverRankOneCubicPathReadout (q n:ℝ) (W n) m₁)).prod
    ((ν n).map (crossoverRankOneCubicPathReadout (q n:ℝ) (W n) m₂))=_
  rw [ProbabilityMeasure.map_prod_map _ _
    (measurable_crossoverRankOneCubicPathReadout _ _ _) (measurable_crossoverRankOneCubicPathReadout _ _ _)]

end NHBandPoisson
