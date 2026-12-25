module

public import NHBandPoisson.FullPlanarPoissonMatching
public import NHBandPoisson.CommonMarginalCouplings
public import NHBandPoisson.Disintegration
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Couple an entire sequence of spectra to one planar Poisson
sample and apply Borel–Cantelli to the matching events. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace NHBandPoisson

theorem ae_eventually_mem_of_summable_failure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hSum : Summable ε)
    (hProb : ∀ n, 1 - ε n ≤ μ.real (E n)) :
    ∀ᵐ a ∂μ, ∀ᶠ n in atTop, a ∈ E n := by
  have hLe (n : ℕ) : μ (E n)ᶜ ≤ ENNReal.ofReal (ε n) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n)ᶜ)]
    apply ENNReal.ofReal_le_ofReal
    change μ.real (E n)ᶜ ≤ ε n
    rw [measureReal_compl (hE n),probReal_univ]
    linarith only [hProb n]
  have hFin : ∑' n, μ (E n)ᶜ ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg hε hSum]
    exact ENNReal.tsum_le_tsum hLe
  filter_upwards [ae_eventually_notMem hFin] with a ha
  exact ha.mono fun n hn ↦ by simpa only [mem_compl_iff,not_not] using hn

open FinitePlanarPoisson (windowState MatchesWithin)
open PlanarPoissonSample (boundedWindowState)

theorem exists_jointPlanarPoissonMatching {W L : ℕ → ℕ}
    (μ : ∀ n, Measure (BandMatrix (W n) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (s : ℕ → ℝ) (z : ℕ → ℂ) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (k : ℕ → ℕ) (r ε : ℕ → ℝ)
    (h : ∀ n, FullPlanarWindowPoissonMatching (μ n) (s n) (z n) (U n) (k n) (r n) (ε n)) :
    ∃ P : Measure (PlanarPoissonSample.State × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = PlanarPoissonSample.law ∧ (∀ n, P.map (fun p ↦ p.2 n) = μ n) ∧
      ∀ n, 1 - ε n ≤ P.real {p | MatchesWithin (r n)
        (windowState (U n) (fun j ↦ (s n:ℂ)*(orderedEigenvalues (p.2 n) j-z n)))
        (boundedWindowState (k n) (U n) p.1)} := by
  classical
  choose γ hFirst hSecond hSuccess using h
  have : ∀ n, IsProbabilityMeasure (γ n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      (hFirst n |>.symm ▸ inferInstanceAs (IsProbabilityMeasure PlanarPoissonSample.law))
  have : ∀ n, StandardBorelSpace (BandMatrix (W n) (L n)) := fun n ↦ standardBorelSpace_bandMatrix _ _
  have : ∀ n, Nonempty (BandMatrix (W n) (L n)) := fun _ ↦ ⟨0⟩
  obtain ⟨P,hP,hPair⟩ := exists_jointLaw_of_common_firstMarginal PlanarPoissonSample.law γ hFirst
  refine ⟨P,hP,?_,?_⟩
  · intro n
    have hProj : Measurable (fun p : PlanarPoissonSample.State × (∀ i, BandMatrix (W i) (L i)) ↦
        (p.1,p.2 n)) := measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
    calc
      _ = (P.map (fun p ↦ (p.1,p.2 n))).map Prod.snd :=
        (Measure.map_map measurable_snd hProj).symm
      _ = _ := (congrArg (Measure.map Prod.snd) (hPair n)).trans (hSecond n)
  · intro n
    have hProj : Measurable (fun p : PlanarPoissonSample.State × (∀ i, BandMatrix (W i) (L i)) ↦
        (p.1,p.2 n)) := measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
    let E := {p : PlanarPoissonSample.State × BandMatrix (W n) (L n) | MatchesWithin (r n)
      (windowState (U n) (fun j ↦ (s n:ℂ)*(orderedEigenvalues p.2 j-z n)))
      (boundedWindowState (k n) (U n) p.1)}
    have hE : MeasurableSet E :=
      (((FinitePlanarPoisson.measurable_windowState (hU n)).comp
          ((measurable_unfoldedRingEigenvalues (s n) (z n)).comp measurable_snd)).prodMk
        ((PlanarPoissonSample.measurable_boundedWindowState (k n) (hU n)).comp measurable_fst))
        (FinitePlanarPoisson.measurableSet_matchesWithin _)
    change 1 - ε n ≤ P.real ((fun p ↦ (p.1,p.2 n)) ⁻¹' E)
    rw [Measure.real,← Measure.map_apply hProj hE,hPair n]
    exact hSuccess n

theorem exists_jointPlanarPoissonMatching_ae_eventually {W L : ℕ → ℕ}
    (μ : ∀ n, Measure (BandMatrix (W n) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (s : ℕ → ℝ) (z : ℕ → ℂ) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (k : ℕ → ℕ) (r ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hSum : Summable ε)
    (h : ∀ n, FullPlanarWindowPoissonMatching (μ n) (s n) (z n) (U n) (k n) (r n) (ε n)) :
    ∃ P : Measure (PlanarPoissonSample.State × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = PlanarPoissonSample.law ∧ (∀ n, P.map (fun p ↦ p.2 n) = μ n) ∧
      ∀ᵐ p ∂P, ∀ᶠ n in atTop, MatchesWithin (r n)
        (windowState (U n) (fun j ↦ (s n:ℂ)*(orderedEigenvalues (p.2 n) j-z n)))
        (boundedWindowState (k n) (U n) p.1) := by
  obtain ⟨P,hP,hMarg,hProb⟩ := exists_jointPlanarPoissonMatching μ s z U hU k r ε h
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    measurable_fst.aemeasurable).mp (hP.symm ▸ inferInstanceAs (IsProbabilityMeasure PlanarPoissonSample.law))
  refine ⟨P,hP,hMarg,ae_eventually_mem_of_summable_failure P _ ?_ hε hSum hProb⟩
  intro n
  have hX : Measurable (fun p : PlanarPoissonSample.State × (∀ i, BandMatrix (W i) (L i)) ↦ p.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  exact (((FinitePlanarPoisson.measurable_windowState (hU n)).comp
      ((measurable_unfoldedRingEigenvalues (s n) (z n)).comp hX)).prodMk
    ((PlanarPoissonSample.measurable_boundedWindowState (k n) (hU n)).comp measurable_fst))
    (FinitePlanarPoisson.measurableSet_matchesWithin _)

end NHBandPoisson
