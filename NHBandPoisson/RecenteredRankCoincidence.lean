module

public import NHBandPoisson.FiniteSelectionsVagueCoincidence
public import NHBandPoisson.PoissonTranslatedRadialOrder
public import NHBandPoisson.ClusteredRingOpenPoissonCoupling

/-! Selected ranks centered at different nearby locations can represent
the same actual eigenvalue. Comparing them in the anchor coordinates
gives eventual agreement of this coincidence with the Poisson limit. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace NHBandPoisson

theorem eventually_rankedRecenteredBandSelections_eq_iff
    {W L : ℕ → ℕ} (A : ∀ n, BandMatrix (W n) (L n)) {s : ℕ → ℝ} (hs : ∀ n, s n ≠ 0)
    (a : ℕ → ℂ) (e f : ℕ → ℂ) {d g : ℂ}
    (he : Tendsto e atTop (𝓝 d)) (hf : Tendsto f atTop (𝓝 g))
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (p : PlanarPoissonSample.State) (q r : ℕ)
    (hO : StrictMono (fun q ↦ ‖PlanarPoissonSample.radialSpectralPoint p q‖))
    (hAtoms : PlanarPoissonSample.atoms p = Measure.sum (fun q ↦ Measure.dirac (PlanarPoissonSample.radialSpectralPoint p q)))
    (hV : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite
      (fun i ↦ (s n : ℂ) * (orderedEigenvalues (A n) i - a n))) atTop (𝓝 (PlanarPoissonSample.configuration p)))
    (hE : Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (a n + e n / (s n : ℂ)) (A n) q)
      atTop (𝓝 (PlanarPoissonSample.translatedRadialSpectralPoint d p q)))
    (hF : Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (a n + f n / (s n : ℂ)) (A n) r)
      atTop (𝓝 (PlanarPoissonSample.translatedRadialSpectralPoint g p r))) :
    ∀ᶠ n in atTop, rankedUnfoldedBandSpectrum (s n) (a n + e n / (s n : ℂ)) (A n) q + e n =
      rankedUnfoldedBandSpectrum (s n) (a n + f n / (s n : ℂ)) (A n) r + f n ↔
      PlanarPoissonSample.translatedRadialSpectralPoint d p q + d =
        PlanarPoissonSample.translatedRadialSpectralPoint g p r + g := by
  let X (n : ℕ) (i : Fin (Fintype.card (Site (W n) (L n)))) :=
    (s n : ℂ) * (orderedEigenvalues (A n) i - a n)
  apply eventually_finiteSelections_eq_iff_of_vague X hV (hE.add he) (hF.add hf)
  · have hDim : Tendsto (fun n ↦ Fintype.card (Fin (Fintype.card (Site (W n) (L n))))) atTop atTop := by
      simpa only [Fintype.card_fin, card_site] using hN
    filter_upwards [hDim.eventually_gt_atTop q, hDim.eventually_gt_atTop r] with n hq hr
    constructor
    · let E (i : Fin (Fintype.card (Site (W n) (L n)))) :=
        (s n : ℂ) * (orderedEigenvalues (A n) i - (a n + e n / (s n : ℂ)))
      obtain ⟨i, hi⟩ := exists_finiteRankedReadout_eq_point_of_lt_card E hq
      refine ⟨i, ?_⟩
      change finiteRankedReadout (fun j ↦ ‖E j‖) E 0 q + e n = X n i
      rw [hi, show E i = X n i - e n from complex_mul_sub_recentered (s n) (hs n) (orderedEigenvalues (A n) i) (a n) (e n)]
      exact sub_add_cancel _ _
    · let F (i : Fin (Fintype.card (Site (W n) (L n)))) :=
        (s n : ℂ) * (orderedEigenvalues (A n) i - (a n + f n / (s n : ℂ)))
      obtain ⟨i, hi⟩ := exists_finiteRankedReadout_eq_point_of_lt_card F hr
      refine ⟨i, ?_⟩
      change finiteRankedReadout (fun j ↦ ‖F j‖) F 0 r + f n = X n i
      rw [hi, show F i = X n i - f n from complex_mul_sub_recentered (s n) (hs n) (orderedEigenvalues (A n) i) (a n) (f n)]
      exact sub_add_cancel _ _
  · intro _
    let k := escapingSequenceRankLabel (fun j ↦ dist (PlanarPoissonSample.radialSpectralPoint p j) d) q
    have hZ : PlanarPoissonSample.translatedRadialSpectralPoint d p q + d = PlanarPoissonSample.radialSpectralPoint p k :=
      sub_add_cancel _ _
    rw [hZ]
    exact exists_ball_mass_one_of_radialEnumeration (p := PlanarPoissonSample.configuration p) hO hAtoms k

end NHBandPoisson
