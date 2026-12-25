module

public import NHBandPoisson.PoissonWindowActiveRadialLabels
public import NHBandPoisson.FiniteSpectralWindowMatchingLabels
public import NHBandPoisson.PeriodicNearestMarkedPoints

/-! A fixed radial rank is stable under a window matching with error
smaller than half its two neighboring radial gaps. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson

theorem exists_pos_radialRank_gap {a : ℕ → ℝ} (hA : StrictMono a) (q : ℕ) :
    ∃ d > 0, (∀ j < q, d ≤ a q - a j) ∧ (∀ j > q, d ≤ a j - a q) := by
  let b := a (q + 1) - a q
  have hb : 0 < b := sub_pos.mpr (hA (Nat.lt_succ_self q))
  by_cases hq : q = 0
  · refine ⟨b, hb, ?_, ?_⟩
    · intro j hj
      omega
    · intro j hj
      exact sub_le_sub_right (hA.monotone (show q + 1 ≤ j by omega)) _
  · let c := a q - a (q - 1)
    have hc : 0 < c := sub_pos.mpr (hA (show q - 1 < q by omega))
    refine ⟨min b c, lt_min hb hc, ?_, ?_⟩
    · intro j hj
      exact (min_le_right _ _).trans (sub_le_sub_left (hA.monotone (show j ≤ q - 1 by omega)) _)
    · intro j hj
      exact (min_le_left _ _).trans (sub_le_sub_right (hA.monotone (show q + 1 ≤ j by omega)) _)

theorem activeWindowLabel_eq_of_radialSpectralPoint
    (x : State) (hOrder : StrictMono (fun q ↦ ‖radialSpectralPoint x q‖))
    (hAtoms : atoms x = Measure.sum (fun q : ℕ ↦ Measure.dirac (radialSpectralPoint x q)))
    (k q : ℕ) {B : Set ℂ} (hB : MeasurableSet B) (hSub : B ⊆ ball (0 : ℂ) k)
    (hMem : radialSpectralPoint x q ∈ B)
    {i j : (Finset.range (boundedWindowState k B x).1 : Set ℕ)}
    (hi : (boundedWindowState k B x).2 i.val = radialSpectralPoint x q)
    (hj : (boundedWindowState k B x).2 j.val = radialSpectralPoint x q) :
    i = j := by
  classical
  let w := radialSpectralPoint x q
  let p := boundedWindowState k B x
  have hOne : atoms x {w} = 1 := by
    rw [hAtoms, Measure.sum_apply _ (measurableSet_singleton w), tsum_eq_single q]
    · exact Measure.dirac_apply_of_mem (mem_singleton w)
    · intro r hr
      have hne : radialSpectralPoint x r ≠ w :=
        fun hEq ↦ hr (hOrder.injective (congrArg norm hEq))
      rw [Measure.dirac_apply' _ (measurableSet_singleton w)]
      simp [hne]
  have hCfg := measure_configuration_eq_card_activeLabels p (measurableSet_singleton w)
  rw [configuration_boundedWindowState k hB hSub] at hCfg
  change (atoms x).restrict B {w} = _ at hCfg
  have hInter : ({w} : Set ℂ) ∩ B = {w} := inter_eq_left.mpr (singleton_subset_iff.mpr hMem)
  rw [Measure.restrict_apply (measurableSet_singleton w), hInter, hOne] at hCfg
  let E := {a : (Finset.range p.1 : Set ℕ) // p.2 a.val ∈ ({w} : Set ℂ)}
  have hCard : Nat.card E = 1 := by exact_mod_cast hCfg.symm
  have hUniq := (Nat.card_eq_one_iff_unique.mp hCard).1
  exact congrArg (fun a : E ↦ a.val) (hUniq.elim ⟨i, hi⟩ ⟨j, hj⟩)

set_option maxHeartbeats 6000000 in
theorem dist_finiteRankedReadout_radialSpectralPoint_le_of_matches
    {J : Type*} [Fintype J] [LinearOrder J] (u : J → ℂ)
    (x : State) (hOrder : StrictMono (fun q ↦ ‖radialSpectralPoint x q‖))
    (hAtoms : atoms x = Measure.sum (fun q : ℕ ↦ Measure.dirac (radialSpectralPoint x q)))
    (k q : ℕ) (hq : ‖radialSpectralPoint x q‖ < k) {r d : ℝ} (hRd : 2 * r < d)
    (hLower : ∀ j < q, d ≤ ‖radialSpectralPoint x q‖ - ‖radialSpectralPoint x j‖)
    (hUpper : ∀ j > q, d ≤ ‖radialSpectralPoint x j‖ - ‖radialSpectralPoint x q‖)
    (hMatch : MatchesWithin r (windowState (ball (0 : ℂ) k) u)
      (boundedWindowState k (ball (0 : ℂ) k) x)) :
    dist (finiteRankedReadout (fun j ↦ ‖u j‖) u 0 q) (radialSpectralPoint x q) ≤ r := by
  classical
  let B := ball (0 : ℂ) (k : ℝ)
  let p := boundedWindowState k B x
  let V := {j : J // u j ∈ B}
  let I := (Finset.range p.1 : Set ℕ)
  obtain ⟨e, hE⟩ := exists_pointLabelMatching_of_matchesWithin_windowState hMatch
  have hMem : radialSpectralPoint x q ∈ B := by simpa [B, mem_ball, dist_zero_right] using hq
  obtain ⟨i, hi⟩ := exists_activeWindowLabel_radialSpectralPoint x hAtoms k q measurableSet_ball Subset.rfl hMem
  let v := e.symm i
  let a (j : V) := ‖u j.val‖
  let b (j : I) := ‖p.2 j.val‖
  have hNear (j : V) : |a j - b (e j)| ≤ r := (abs_norm_sub_norm_le _ _).trans (hE j)
  have hi' : p.2 i.val = radialSpectralPoint x q := hi
  have hNearV : |a v - ‖radialSpectralPoint x q‖| ≤ r := by
    simpa only [b, v, Equiv.apply_symm_apply, hi'] using hNear v
  have hRel (j : V) : (a j < a v ↔ b (e j) < b i) ∧ (a j = a v ↔ j = v) := by
    obtain ⟨t, ht⟩ := exists_radialSpectralPoint_eq_of_activeWindowLabel x hAtoms k measurableSet_ball Subset.rfl (e j)
    have ht' : p.2 (e j).val = radialSpectralPoint x t := ht.symm
    have hNearJ : |a j - ‖radialSpectralPoint x t‖| ≤ r := by simpa only [b, ht'] using hNear j
    rcases lt_trichotomy t q with hLt | hEq | hGt
    · have hAB : a j < a v := by
        have hGap := hLower t hLt
        linarith only [hGap, (abs_le.mp hNearJ).2, (abs_le.mp hNearV).1, hRd]
      have hBB : b (e j) < b i := by simpa only [b, hi', ht'] using hOrder hLt
      exact ⟨iff_of_true hAB hBB, iff_of_false hAB.ne (fun he ↦ hAB.ne (congrArg a he))⟩
    · have hEI : e j = i := activeWindowLabel_eq_of_radialSpectralPoint x hOrder hAtoms k q
        measurableSet_ball Subset.rfl hMem (hEq ▸ ht') hi'
      have hjv : j = v := e.injective (hEI.trans (e.apply_symm_apply i).symm)
      subst j
      simp [v]
    · have hAB : a v < a j := by
        have hGap := hUpper t hGt
        linarith only [hGap, (abs_le.mp hNearJ).1, (abs_le.mp hNearV).2, hRd]
      have hBB : b i < b (e j) := by simpa only [b, hi', ht'] using hOrder hGt
      exact ⟨iff_of_false (not_lt_of_ge hAB.le) (not_lt_of_ge hBB.le),
        iff_of_false hAB.ne.symm (fun he ↦ hAB.ne.symm (congrArg a he))⟩
  have hRank : finiteStrictRank a v = finiteStrictRank b i := by
    unfold finiteStrictRank
    exact Fintype.card_congr (Equiv.subtypeEquiv e (fun j ↦ (hRel j).1))
  let U (j : J) : ℂ × ℝ := (u j, 0)
  let v' : SpectralWindowLabels U B := v
  have hTie : finiteTieRank (fun j ↦ ‖u j‖) v.val = q := by
    have hWindow (j : SpectralWindowLabels U B) : spectralWindowRadius j = spectralWindowRadius v' → j = v' :=
      fun h ↦ (hRel j).2.mp h
    exact (finiteTieRank_eq_windowRank U v' hWindow).trans (hRank.trans
      (finiteStrictRank_activeBallLabel_eq_radialRank x hOrder hAtoms k q hq i hi))
  rw [finiteRankedReadout_eq _ _ hTie, dist_eq_norm]
  have hNear' : ‖u v.val - p.2 (e v).val‖ ≤ r := hE v
  have hEv : e v = i := e.apply_symm_apply i
  rw [hEv, hi'] at hNear'
  exact hNear'

set_option maxHeartbeats 5200000 in
theorem tendsto_finiteRankedReadout_of_matchesWithin_expandingBalls
    {J : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, LinearOrder (J n)]
    (u : ∀ n, J n → ℂ) (x : State)
    (hOrder : StrictMono (fun q ↦ ‖radialSpectralPoint x q‖))
    (hAtoms : atoms x = Measure.sum (fun q : ℕ ↦ Measure.dirac (radialSpectralPoint x q)))
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hMatch : ∀ᶠ n in atTop, MatchesWithin (r n) (windowState (ball (0 : ℂ) (k n)) (u n))
      (boundedWindowState (k n) (ball (0 : ℂ) (k n)) x)) :
    Tendsto (fun n q ↦ finiteRankedReadout (fun j ↦ ‖u n j‖) (u n) 0 q) atTop
      (𝓝 (radialSpectralPoint x)) := by
  have hSize : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  apply tendsto_pi_nhds.mpr
  intro q
  obtain ⟨g, hg, hLo, hHi⟩ := exists_pos_radialRank_gap hOrder q
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [hMatch, hSize.eventually_gt_atTop ‖radialSpectralPoint x q‖,
    (tendsto_order.mp hr).2 (min η (g / 2)) (lt_min hη (half_pos hg))] with n hn hSizeN he
  have hSmall : 2 * r n < g := by linarith only [he.trans_le (min_le_right _ _)]
  exact (dist_finiteRankedReadout_radialSpectralPoint_le_of_matches (u n) x hOrder hAtoms
    (k n) q hSizeN hSmall hLo hHi hn).trans_lt (he.trans_le (min_le_left _ _))

end NHBandPoisson.PlanarPoissonSample
