module

public import NHBandPoisson.PeriodicSampledAnchorPairCountStability

/-! On compact spectral-location continuity sets, vague convergence
yields eventual exact agreement of the integer counts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem ae_eventually_sampledAnchorPairCounts_agree_of_compact
    {W L : ℕ → ℕ} [∀ n, NeZero (L n)] (s : ℕ → ℝ) (z : ℕ → ℂ)
    (P : Measure (FullAnchorCouplingSpace W L))
    (hTarget : P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law)
    (hVague : ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n))
      atTop (𝓝 (MarkedPoissonSample.sampledAnchorProfileConfiguration p.1.1)))
    (b : Bool) {C : Set (ℂ × ℝ)} (hC : IsCompact C) (hNull : markedPairIntensity (frontier C) = 0) :
    ∀ᵐ p ∂P, ∀ᶠ n in atTop, periodicSampledAnchorPairCount b (s n) (z n) C (p.2 n) =
      MarkedPoissonSample.orientedPairCount b C p.1.1 := by
  let D := {b} ×ˢ C
  let B := Prod.fst '' C
  have hBc : IsCompact B := hC.image continuous_fst
  have hD : IsCompact D := isCompact_singleton.prod hC
  have hFront : frontier D = {b} ×ˢ frontier C := by
    rw [show D = {b} ×ˢ C from rfl, frontier_prod_eq, closure_singleton,
      (isClopen_discrete ({b} : Set Bool)).frontier_eq, empty_prod, union_empty]
  have hSub : frontier C ⊆ B ×ˢ univ := fun x hx ↦
    ⟨mem_image_of_mem _ (hC.isClosed.frontier_subset hx), mem_univ _⟩
  have hZero := MarkedPoissonSample.ae_atoms_orientedPairWindow_null b isClosed_frontier.measurableSet
    hBc.measurableSet hBc.isBounded hSub hNull
  have hProj : Measurable (fun p : FullAnchorCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hP := ae_of_ae_map hProj.aemeasurable (hTarget.symm ▸ hZero)
  filter_upwards [hVague, hP] with p hp hMass
  have hVp := continuous_sampledAnchorSpectralProjection.continuousAt.tendsto.comp hp
  rw [sampledAnchorSpectralProjection_poisson] at hVp
  have hMass' : (MarkedPoissonSample.configuration p.1.1).measure (frontier D) = 0 := by
    rw [hFront]
    exact hMass
  have hT := (LocallyFiniteBorelObservation.continuousAt_windowMass hD.measurableSet hD.closure hMass').tendsto.comp hVp
  change Tendsto (fun n ↦ (sampledAnchorSpectralProjection
    (periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n))).measure.real D) atTop
    (𝓝 ((MarkedPoissonSample.configuration p.1.1).measure.real D)) at hT
  have hA (n : ℕ) :
      (sampledAnchorSpectralProjection (periodicSampledAnchorProfileObservation (s n) (z n) (p.2 n))).measure.real D =
        (periodicSampledAnchorPairCount b (s n) (z n) C (p.2 n) : ℝ) := by
    rw [measureReal_def, show D = {b} ×ˢ C from rfl,
      ← periodicSampledAnchorPairCount_cast_eq_measure b (s n) (z n) hC.measurableSet (p.2 n), ENNReal.toReal_natCast]
  have hB : (MarkedPoissonSample.configuration p.1.1).measure.real D =
      (MarkedPoissonSample.orientedPairCount b C p.1.1 : ℝ) := by
    apply MarkedPoissonSample.real_configuration_eq_markedVagueCount p.1.1 hD.measurableSet hBc.isBounded
    exact fun x hx ↦ mem_image_of_mem _ hx.2
  simp_rw [hA, hB] at hT
  exact eventually_eq_of_natCast_tendsto hT

end NHBandPoisson
