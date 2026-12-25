module

public import NHBandPoisson.GridWindowPoissonMatching
public import NHBandPoisson.PlanarPoissonWindowState

/-! The spatial matching coupling can keep the entire unit planar
Poisson sample with its exact law. -/

@[expose] public section

open MeasureTheory Metric Set Filter

namespace NHBandPoisson

/-- Couple a matrix to one full planar Poisson sample. The successful
match concerns the points of the two configurations in the same
observation window. -/
def FullPlanarWindowPoissonMatching {W L : ℕ} (μ : Measure (BandMatrix W L))
    (s : ℝ) (z : ℂ) (U : Set ℂ) (k : ℕ) (r ε : ℝ) : Prop :=
  ∃ γ : Measure (PlanarPoissonSample.State × BandMatrix W L),
    γ.map Prod.fst = PlanarPoissonSample.law ∧ γ.map Prod.snd = μ ∧
      1 - ε ≤ γ.real {p | FinitePlanarPoisson.MatchesWithin r
        (FinitePlanarPoisson.windowState U (fun j ↦ (s:ℂ)*(orderedEigenvalues p.2 j-z)))
        (PlanarPoissonSample.boundedWindowState k U p.1)}

theorem FullPlanarWindowPoissonMatching.mono {W L : ℕ} {μ : Measure (BandMatrix W L)}
    {s : ℝ} {z : ℂ} {U : Set ℂ} {k : ℕ} {r r' ε ε' : ℝ}
    (h : FullPlanarWindowPoissonMatching μ s z U k r ε)
    (hr : r ≤ r') (hε : ε ≤ ε') :
    FullPlanarWindowPoissonMatching μ s z U k r' ε' := by
  obtain ⟨γ,h₁,h₂,hProb⟩ := h
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff
    measurable_fst.aemeasurable).mp (h₁.symm ▸ inferInstanceAs (IsProbabilityMeasure PlanarPoissonSample.law))
  refine ⟨γ,h₁,h₂,(sub_le_sub_left hε 1).trans (hProb.trans (measureReal_mono ?_))⟩
  rintro p ⟨e,he⟩
  exact ⟨e,fun j ↦ (he j).trans hr⟩

theorem fullPlanarWindowPoissonMatching_of_gridCounts {W L : ℕ} {I : Type*} [Fintype I]
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 0 < m) (cells : I ≃ Fin m × Fin m)
    {U : Set ℂ} (hU : MeasurableSet U) (hUR : U ⊆ planarRectangle (-R) R (-R) R)
    (k : ℕ) (hUk : U ⊆ ball (0:ℂ) k)
    (hNull : ∀ B : Set ℂ, MeasurableSet B → volume B = 0 →
      ∀ᵐ A ∂μ, scaledBandWindowCount s z B A = 0)
    {ε : ℝ} (hVar : ∀ S : Set (I → ℕ),
      |(scaledBandWindowCountVectorLaw μ s z (fun i ↦ U ∩ planarGridCell R m (cells i))).real S -
        (PlanarPoissonSample.borelWindowCountVectorLaw (fun i ↦ U ∩ planarGridCell R m (cells i))).real S| ≤ ε) :
    FullPlanarWindowPoissonMatching μ s z U k (4*R/(m:ℝ)) ε := by
  have hUb : Bornology.IsBounded U := (isBounded_ball.subset hUk)
  obtain ⟨γ,h₁,h₂,hProb⟩ := exists_gridWindowPoissonMatchingCoupling_of_counts μ s z hR hm cells
    hU hUR hUb PlanarPoissonSample.law (PlanarPoissonSample.measurable_boundedWindowState k hU)
    (PlanarPoissonSample.map_law_configuration_boundedWindowState k hU hUk hUb) hNull hVar
  refine ⟨γ.map Prod.swap, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h₂
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h₁
  have hE : MeasurableSet {p : PlanarPoissonSample.State × BandMatrix W L |
      FinitePlanarPoisson.MatchesWithin (4*R/(m:ℝ))
        (FinitePlanarPoisson.windowState U (fun j ↦ (s:ℂ)*(orderedEigenvalues p.2 j-z)))
        (PlanarPoissonSample.boundedWindowState k U p.1)} :=
    (((FinitePlanarPoisson.measurable_windowState hU).comp
        ((measurable_unfoldedRingEigenvalues s z).comp measurable_snd)).prodMk
      ((PlanarPoissonSample.measurable_boundedWindowState k hU).comp measurable_fst))
      (FinitePlanarPoisson.measurableSet_matchesWithin _)
  rw [Measure.real,Measure.map_apply measurable_swap hE]
  exact hProb

end NHBandPoisson
