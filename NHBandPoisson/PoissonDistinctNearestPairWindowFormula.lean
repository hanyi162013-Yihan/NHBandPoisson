module

public import NHBandPoisson.PoissonDistinctNearestPairReadout
public import NHBandPoisson.PoissonSharedNearestWindowFormula

/-! The ordered pair of distinct nearest locations has an exact
density on bounded Borel sets in the product plane. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Classical

namespace NHBandPoisson.PlanarPoissonSample

def distinctNearestPairDensity (a b : ℂ) : ℂ × ℂ → ℝ :=
  (distinctNearestPairEligible a b).indicator
    (fun z ↦ Real.exp (-volume.real (ball a (dist z.1 a) ∪ ball b (dist z.2 b))))

theorem measurable_distinctNearestPairDensity (a b : ℂ) : Measurable (distinctNearestPairDensity a b) := by
  have hM : Measurable (fun z : ℂ × ℂ ↦ volume (Prod.mk z ⁻¹' distinctNearestPairForbidden a b)) :=
    measurable_measure_prodMk_left (measurableSet_distinctNearestPairForbidden a b)
  simp only [distinctNearestPairDensity, ← distinctNearestPairForbidden_section]
  exact (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hM).neg)).indicator
    (measurableSet_distinctNearestPairEligible a b)

theorem distinctNearestPairDensity_nonneg (a b : ℂ) (z : ℂ × ℂ) : 0 ≤ distinctNearestPairDensity a b z := by
  by_cases hz : z ∈ distinctNearestPairEligible a b
  · rw [distinctNearestPairDensity, indicator_of_mem hz]
    exact Real.exp_nonneg _
  · rw [distinctNearestPairDensity, indicator_of_notMem hz]

theorem distinctNearestPairDensity_le_one (a b : ℂ) (z : ℂ × ℂ) : distinctNearestPairDensity a b z ≤ 1 := by
  by_cases hz : z ∈ distinctNearestPairEligible a b
  · rw [distinctNearestPairDensity, indicator_of_mem hz, ← Real.exp_zero, Real.exp_le_exp]
    exact neg_nonpos.mpr measureReal_nonneg
  · rw [distinctNearestPairDensity, indicator_of_notMem hz]
    exact zero_le_one

theorem distinctNearestPairForbidden_subset_ball {a b : ℂ} {z : ℂ × ℂ} {r : ℝ}
    (hz₁ : z.1 ∈ ball 0 r) (hz₂ : z.2 ∈ ball 0 r) :
    Prod.mk z ⁻¹' distinctNearestPairForbidden a b ⊆ ball 0 (r + 2 * max ‖a‖ ‖b‖ + 1) := by
  rw [distinctNearestPairForbidden_section]
  apply union_subset
  · exact (subset_union_left.trans (sharedNearestForbidden_section a b z.1).symm.subset).trans
      (sharedNearestForbidden_subset_ball hz₁)
  · exact (subset_union_right.trans (sharedNearestForbidden_section a b z.2).symm.subset).trans
      (sharedNearestForbidden_subset_ball hz₂)

set_option maxHeartbeats 13500000 in
theorem real_distinctNearestPair_mem_eq_integral (a b : ℂ) {B : Set (ℂ × ℂ)}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    law.real (distinctNearestPairEvent a b ∩ nearestPairAt a b ⁻¹' B) =
      ∫ z in B, distinctNearestPairDensity a b z := by
  obtain ⟨r, hr, hBR⟩ := hBb.subset_ball_lt 0 ((0, 0) : ℂ × ℂ)
  let D := ball (0 : ℂ) (r + 2 * max ‖a‖ ‖b‖ + 1)
  have hDR : r ≤ r + 2 * max ‖a‖ ‖b‖ + 1 := by
    linarith only [le_max_left ‖a‖ ‖b‖, norm_nonneg a]
  have hParts z (hz : z ∈ B) : z.1 ∈ ball (0 : ℂ) r ∧ z.2 ∈ ball (0 : ℂ) r := by
    have h := mem_ball.mp (hBR hz)
    rwa [Prod.dist_eq, max_lt_iff] at h
  have hBD : B ⊆ D ×ˢ D := fun z hz ↦
    ⟨ball_subset_ball hDR (hParts z hz).1, ball_subset_ball hDR (hParts z hz).2⟩
  have hGuard z (hz : z ∈ B) : Prod.mk z ⁻¹' distinctNearestPairForbidden a b ⊆ D :=
    distinctNearestPairForbidden_subset_ball (hParts z hz).1 (hParts z hz).2
  have hD : MeasurableSet D := measurableSet_ball
  have hDb : Bornology.IsBounded D := isBounded_ball
  let σ := (volume : Measure ℂ).restrict D
  letI : IsFiniteMeasure σ := ⟨by
    change volume.restrict D univ < ∞
    rw [Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top hDb⟩
  have hPos : σ univ ≠ 0 := by
    change volume.restrict D univ ≠ 0
    rw [Measure.restrict_apply_univ]
    exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self (hr.trans_le hDR)⟩).ne'
  let E := distinctNearestPairEligible a b
  let G := distinctNearestPairForbidden a b
  let Q := distinctNearestPairEvent a b ∩ nearestPairAt a b ⁻¹' B
  have hE : MeasurableSet E := measurableSet_distinctNearestPairEligible a b
  have hG : MeasurableSet G := measurableSet_distinctNearestPairForbidden a b
  have hQ : MeasurableSet Q := (measurableSet_distinctNearestPairEvent a b).inter ((measurable_nearestPairAt a b) hB)
  let f := FinitePlanarPoisson.competitorFreePairCount (B ∩ E) G
  have hf : Measurable f := FinitePlanarPoisson.measurable_competitorFreePairCount (hB.inter hE) hG
  have hTransfer : (∫ p, f p ∂FinitePlanarPoisson.stateLaw σ) = law.real Q := by
    apply integral_windowReadout_eq_measureReal_of_ae_indicator hD hDb hQ hf
    have hGood (c : ℂ) := (ae_distinct_radialSpectralPoint_distances c).and (ae_tendsto_radialSpectralPoint_dist_atTop c)
    filter_upwards [ae_atoms_eq_sum_radialSpectralPoint, hGood a, hGood b] with p hAtoms ha hb x hConf
    have hI : Injective (radialSpectralPoint p) := fun i j h ↦ ha.1 (congrArg (fun w : ℂ ↦ dist w a) h)
    exact competitorFreePairCount_eq_indicator_distinctNearest p x a b B D hBD hGuard
      hI hAtoms hConf ha.1 ha.2 hb.1 hb.2
  change law.real Q = _
  rw [← hTransfer]
  have h := FinitePlanarPoisson.integral_competitorFreePairCount σ hPos (hB.inter hE) hG
  change (∫ p, f p ∂FinitePlanarPoisson.stateLaw σ) = _ at h
  rw [h, distinctNearestPairDensity, setIntegral_indicator hE]
  change (∫ z in B ∩ E, Real.exp (-σ.real (Prod.mk z ⁻¹' G)) ∂
    ((volume : Measure ℂ).restrict D).prod ((volume : Measure ℂ).restrict D)) = _
  rw [Measure.prod_restrict, Measure.restrict_restrict (hB.inter hE),
    inter_eq_left.mpr (inter_subset_left.trans hBD), ← Measure.volume_eq_prod]
  apply setIntegral_congr_fun (hB.inter hE)
  intro z hz
  have hM : MeasurableSet (Prod.mk z ⁻¹' G) := hG.preimage measurable_prodMk_left
  change Real.exp (-((volume.restrict D) (Prod.mk z ⁻¹' G)).toReal) =
    Real.exp (-(volume (ball a (dist z.1 a) ∪ ball b (dist z.2 b))).toReal)
  rw [Measure.restrict_apply hM, inter_eq_left.mpr (hGuard z hz.1),
    distinctNearestPairForbidden_section]

end NHBandPoisson.PlanarPoissonSample
