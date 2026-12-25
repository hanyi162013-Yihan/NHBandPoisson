module

public import NHBandPoisson.PoissonSampledAnchorRadialAtoms
public import NHBandPoisson.LocallyFiniteVagueSecondCountable

/-! Ordered convergence controls vague convergence by truncating
at the first rank beyond the support of each compactly supported test. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric Function
open scoped Classical CompactlySupported ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

theorem exists_spectral_bound_on_sampledAnchorProfileTest (f : C_c(SampledAnchorProfilePoint, ℝ)) :
    ∃ R : ℝ, ∀ (p : SampledAnchorProfilePoint), R ≤ ‖p.2.1.1‖ → f p = 0 := by
  let projection (p : SampledAnchorProfilePoint) := p.2.1.1
  have hc : Continuous projection := continuous_fst.comp (continuous_fst.comp continuous_snd)
  obtain ⟨R, _, hSupport⟩ := (f.hasCompactSupport.image hc).isBounded.subset_ball_lt 0 (0 : ℂ)
  refine ⟨R, fun p hp ↦ ?_⟩
  by_contra! h
  have hMem : p.2.1.1 ∈ ball (0 : ℂ) R :=
    hSupport ⟨p, subset_tsupport _ (Function.mem_support.mpr h), rfl⟩
  rw [mem_ball, dist_zero_right] at hMem
  exact hp.not_gt hMem

theorem testIntegral_periodicSampledAnchorProfileObservation_eq_prefix {W L : ℕ} [NeZero L]
    [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ) (p : FullAnchorInput W L)
    {q : ℕ} (hq : q < Fintype.card (Site W L)) (f : C_c(SampledAnchorProfilePoint, ℝ))
    (hf : ∀ b j, q ≤ j → j < Fintype.card (Site W L) → f (b, orderedFullSampledAnchorProfiles s z p j b) = 0) :
    testIntegral f (periodicSampledAnchorProfileObservation s z p) =
      ∑ b : Bool, ∑ j ∈ Finset.range q, f (b, orderedFullSampledAnchorProfiles s z p j b) := by
  rw [periodicSampledAnchorProfileObservation, testIntegral_finite_ofAtoms, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  let g (j : ℕ) := f (b, orderedFullSampledAnchorProfiles s z p j b)
  calc
    _ = ∑ j : Fin (Fintype.card (Site W L)), g j.val := by
      apply Finset.sum_congr rfl
      intro j _
      have he : rankIndexWithFallback (Fintype.card (Site W L)) j.val = j :=
        Fin.ext (rankIndexWithFallback_val_eq j.isLt)
      simp only [g, orderedFullSampledAnchorProfiles, he]
    _ = ∑ j ∈ Finset.range (Fintype.card (Site W L)), g j := Fin.sum_univ_eq_sum_range _ _
    _ = ∑ j ∈ Finset.range q, g j := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr hq.le)
      intro j hj hn
      exact hf b j (Nat.le_of_not_gt (fun h ↦ hn (Finset.mem_range.mpr h))) (Finset.mem_range.mp hj)

theorem tendsto_periodicSampledAnchorProfileObservation_of_ordered {W L : ℕ → ℕ}
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (p : ∀ n, FullAnchorInput (W n) (L n)) (x : MarkedPoissonSample.State)
    (hOrder : StrictMono (fun j ↦ ‖(MarkedPoissonSample.nearestMarkedPoint x j).1‖))
    (hAtoms : PlanarPoissonSample.atoms (MarkedPoissonSample.forgetLocations x) =
      Measure.sum (fun j : ℕ ↦ Measure.dirac (MarkedPoissonSample.nearestMarkedPoint x j).1))
    (hMarked : MarkedPoissonSample.sampledAnchorProfileAtoms x =
      Measure.sum (fun i : Bool × ℕ ↦ Measure.dirac (i.1, poissonOrderedSampledAnchorProfiles x i.2 i.1)))
    (hT : Tendsto (fun n ↦ orderedFullSampledAnchorProfiles (s n) (z n) (p n)) atTop
      (𝓝 (poissonOrderedSampledAnchorProfiles x))) :
    Tendsto (fun n ↦ periodicSampledAnchorProfileObservation (s n) (z n) (p n)) atTop
      (𝓝 (MarkedPoissonSample.sampledAnchorProfileConfiguration x)) := by
  apply tendsto_iff_testIntegral.mpr
  intro f
  obtain ⟨R, hR⟩ := exists_spectral_bound_on_sampledAnchorProfileTest f
  obtain ⟨q, hq⟩ := MarkedPoissonSample.exists_radius_lt_nearestMarkedPoint x hOrder hAtoms R
  let F n := orderedFullSampledAnchorProfiles (s n) (z n) (p n)
  let G := poissonOrderedSampledAnchorProfiles x
  have hCoordinate (j : ℕ) (b : Bool) : Tendsto (fun n ↦ F n j b) atTop (𝓝 (G j b)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hT j) b
  have hValid : ∀ᶠ n in atTop, q < Fintype.card (Site (W n) (L n)) := by
    simpa only [card_site, Nat.succ_le_iff] using (tendsto_atTop.mp hN (q + 1))
  have hOutside (b : Bool) : ∀ᶠ n in atTop, R < ‖(F n q b).1.1‖ := by
    have hNorm : Tendsto (fun n ↦ ‖(F n q b).1.1‖) atTop (𝓝 ‖(G q b).1.1‖) :=
      ((continuous_norm.comp (continuous_fst.comp continuous_fst)).continuousAt.tendsto).comp (hCoordinate q b)
    exact (tendsto_order.mp hNorm).1 R hq
  have hBoth : ∀ᶠ n in atTop, ∀ b : Bool, R < ‖(F n q b).1.1‖ :=
    (Filter.eventually_all).mpr hOutside
  have hActual : (fun n ↦ testIntegral f (periodicSampledAnchorProfileObservation (s n) (z n) (p n))) =ᶠ[atTop]
      (fun n ↦ ∑ b : Bool, ∑ j ∈ Finset.range q, f (b, F n j b)) := by
    filter_upwards [hValid, hBoth] with n hn ho
    apply testIntegral_periodicSampledAnchorProfileObservation_eq_prefix (s n) (z n) (p n) hn
    intro b j hj hjValid
    have hMono := monotone_periodicNearestMarkedPoint_norm b (s n) (z n) (p n).1
      (a := rankIndexWithFallback _ q) (b := rankIndexWithFallback _ j)
      (show (rankIndexWithFallback _ q).val ≤ (rankIndexWithFallback _ j).val by
        rw [rankIndexWithFallback_val_eq hn, rankIndexWithFallback_val_eq hjValid]
        exact hj)
    exact hR (b, F n j b) ((ho b).le.trans hMono)
  rw [MarkedPoissonSample.testIntegral_sampledAnchorProfileConfiguration_eq_prefix x hMarked q f
    (fun b j hj ↦ hR (b, G j b) (hq.le.trans (hOrder.monotone hj)))]
  apply Tendsto.congr' hActual.symm
  apply tendsto_finsetSum
  intro b _
  apply tendsto_finsetSum
  intro j _
  exact (f.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp (hCoordinate j b)

end NHBandPoisson
