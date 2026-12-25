module

public import NHBandPoisson.PoissonCenteredSwitchIntensityFactorization
public import NHBandPoisson.PoissonCenteredSwitchLocality
public import NHBandPoisson.PoissonNearestSingleSwitchLimit
public import NHBandPoisson.RealBisectorOrder

/-! On the single-switch event the displacement measure consists
of the centered pair of endpoint winners. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def poissonSwitchDisplacementWindow (r : ℝ) (p : State) : Measure (ℂ × ℂ) :=
  (poissonLocalCenteredSwitchMeasure 0 r p).map Prod.snd

theorem measurable_poissonSwitchDisplacementWindow (r : ℝ) :
    Measurable (poissonSwitchDisplacementWindow r) :=
  (Measure.measurable_map _ measurable_snd).comp (measurable_poissonLocalCenteredSwitchMeasure 0 r)

theorem law_bind_poissonSwitchDisplacementWindow (r : ℝ) :
    law.bind (poissonSwitchDisplacementWindow r) = ENNReal.ofReal r • poissonCenteredSwitchMarkIntensity := by
  ext B hB
  rw [Measure.bind_apply hB (measurable_poissonSwitchDisplacementWindow r).aemeasurable,Measure.smul_apply,smul_eq_mul]
  have hEval (p : State) : poissonSwitchDisplacementWindow r p B =
      poissonCenteredLineSwitchMeasure p (Ioo 0 r ×ˢ B) := by
    rw [poissonSwitchDisplacementWindow,Measure.map_apply measurable_snd hB,
      poissonLocalCenteredSwitchMeasure,zero_add,
      Measure.restrict_apply (measurable_snd hB),inter_comm,← Set.prod_eq]
  simp_rw [hEval]
  rw [← expectedPoissonCenteredLineSwitchMeasure_apply (measurableSet_Ioo.prod hB),
    expectedPoissonCenteredLineSwitchMeasure_prod,Measure.prod_prod,Real.volume_Ioo,sub_zero]

def clampSwitchTime (r : ℝ) (q : ℂ × ℂ) : ℝ :=
  max 0 (min r (realBisectorTime q))

def clampedSwitchDisplacements (r : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.1-(clampSwitchTime r q:ℂ),q.2-(clampSwitchTime r q:ℂ))

theorem measurable_clampedSwitchDisplacements (r : ℝ) : Measurable (clampedSwitchDisplacements r) := by
  have hTime : Measurable (clampSwitchTime r) :=
    measurable_const.max (measurable_const.min measurable_realBisectorTime)
  have hc := Complex.continuous_ofReal.measurable.comp hTime
  exact (measurable_fst.sub hc).prodMk (measurable_snd.sub hc)

def switchEndpointDisplacements (r : ℝ) (p : State) : ℂ × ℂ :=
  clampedSwitchDisplacements r (nearestPairAt 0 (r:ℂ) p)

theorem measurable_switchEndpointDisplacements (r : ℝ) : Measurable (switchEndpointDisplacements r) :=
  (measurable_clampedSwitchDisplacements r).comp (measurable_nearestPairAt _ _)

theorem dist_clampedSwitchDisplacements_le {r : ℝ} (hr : 0 ≤ r) (q : ℂ × ℂ) :
    dist (clampedSwitchDisplacements r q) q ≤ r := by
  have hTime : 0 ≤ clampSwitchTime r q := le_max_left _ _
  have hBound : clampSwitchTime r q ≤ r := max_le hr (min_le_left _ _)
  change max (dist (q.1-(clampSwitchTime r q:ℂ)) q.1)
    (dist (q.2-(clampSwitchTime r q:ℂ)) q.2) ≤ r
  simp only [dist_eq_norm,sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_of_nonneg hTime,max_self]
  exact hBound

set_option maxHeartbeats 14000000 in
theorem poissonLocalCenteredSwitchMeasure_eq_dirac_of_singleNearestSwitch
    {r : ℝ} (hr : 0 < r) {p : State} (hp : singleNearestSwitch r p) :
    poissonLocalCenteredSwitchMeasure 0 r p =
      Measure.dirac (r*pairBisectorFraction r (nearestPairAt 0 (r:ℂ) p),switchEndpointDisplacements r p) := by
  let x := radialSpectralPoint p
  let q := nearestPairAt 0 (r:ℂ) p
  let c := r*pairBisectorFraction r q
  obtain ⟨hc,hEq,hWin⟩ := hp
  have hL : q.1 ∈ range x := by
    change nearestAtomAt 0 p ∈ range (radialSpectralPoint p)
    rw [nearestAtomAt_eq_radialSpectralPoint_label]
    exact mem_range_self _
  have hR : q.2 ∈ range x := by
    change nearestAtomAt (r:ℂ) p ∈ range (radialSpectralPoint p)
    rw [nearestAtomAt_eq_radialSpectralPoint_label]
    exact mem_range_self _
  obtain ⟨i₀,hi₀⟩ := hL
  obtain ⟨j₀,hj₀⟩ := hR
  have hRe : q.1.re < q.2.re :=
    re_lt_of_strict_distance_exchange hr ((hWin 0 ⟨le_rfl,hr.le⟩).1.mpr hc.1)
      ((hWin r ⟨hr.le,le_rfl⟩).2.1.mpr hc.2)
  have hTime : realBisectorTime q = c := realBisectorTime_eq_of_dist_eq hRe.ne' hEq
  have hCenter : clampSwitchTime r q = c := by
    rw [clampSwitchTime,hTime,min_eq_right hc.2.le,max_eq_right hc.1.le]
  let m : SegmentSwitchMark := (c,q.1-(c:ℂ),q.2-(c:ℂ))
  have hM : centeredLineSwitchMarks x ∩ Prod.fst ⁻¹' Ioo 0 r = {m} := by
    ext w
    constructor
    · rintro ⟨⟨i,j,hOrder,hMin,hTie,hPair⟩,hT⟩
      have hOnly (k : ℕ) (hk : ∀ l, dist (x k) (w.1:ℂ) ≤ dist (x l) (w.1:ℂ)) :
          x k = q.1 ∨ x k = q.2 := by
        by_contra! h
        have hFar := (hWin w.1 (Ioo_subset_Icc_self hT)).2.2 k h.1 h.2
        have hl : dist (x k) (w.1:ℂ) ≤ dist q.1 (w.1:ℂ) := by simpa only [hi₀] using hk i₀
        have hr : dist (x k) (w.1:ℂ) ≤ dist q.2 (w.1:ℂ) := by simpa only [hj₀] using hk j₀
        exact hFar.not_ge (le_min hl hr)
      have hJ (k : ℕ) : dist (x j) (w.1:ℂ) ≤ dist (x k) (w.1:ℂ) := hTie ▸ hMin k
      have hPairIds : x i = q.1 ∧ x j = q.2 := by
        rcases hOnly i hMin with hi | hi <;> rcases hOnly j hJ with hj | hj
        · exact (lt_irrefl _ (by simpa only [hi,hj] using hOrder)).elim
        · exact ⟨hi,hj⟩
        · exact (hRe.not_gt (by simpa only [hi,hj] using hOrder)).elim
        · exact (lt_irrefl _ (by simpa only [hi,hj] using hOrder)).elim
      obtain ⟨hi,hj⟩ := hPairIds
      have hT₀ : realBisectorTime q = w.1 := realBisectorTime_eq_of_dist_eq (u := q.1) (v := q.2) hRe.ne'
        (by simpa only [hi,hj] using hTie)
      have he : w.1 = c := hT₀.symm.trans hTime
      exact Prod.ext he (by rw [hPair,hi,hj,he])
    · rintro rfl
      refine ⟨⟨i₀,j₀,?_,?_,?_,?_⟩,hc⟩
      · simpa only [hi₀,hj₀] using hRe
      · intro k
        change dist (x i₀) (c:ℂ) ≤ dist (x k) (c:ℂ)
        rw [hi₀]
        by_cases hk : x k = q.1
        · rw [hk]
        by_cases hk' : x k = q.2
        · rw [hk']
          exact hEq.le
        have hFar := (hWin c (Ioo_subset_Icc_self hc)).2.2 k hk hk'
        rw [← hEq,min_self] at hFar
        exact hFar.le
      · change dist (x i₀) (c:ℂ) = dist (x j₀) (c:ℂ)
        rwa [hi₀,hj₀]
      · change (q.1-(c:ℂ),q.2-(c:ℂ)) = (x i₀-(c:ℂ),x j₀-(c:ℂ))
        rw [hi₀,hj₀]
  change (poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo 0 (0+r)) = _
  rw [zero_add,poissonCenteredLineSwitchMeasure,centeredLineSwitchCountingMeasure,
    Measure.restrict_restrict (measurable_fst measurableSet_Ioo),inter_comm,hM,Measure.restrict_singleton,
    Measure.count_singleton,one_smul]
  change Measure.dirac m = Measure.dirac (c,q.1-(clampSwitchTime r q:ℂ),q.2-(clampSwitchTime r q:ℂ))
  rw [hCenter]

theorem poissonSwitchDisplacementWindow_eq_dirac_of_singleNearestSwitch
    {r : ℝ} (hr : 0 < r) {p : State} (hp : singleNearestSwitch r p) :
    poissonSwitchDisplacementWindow r p = Measure.dirac (switchEndpointDisplacements r p) := by
  rw [poissonSwitchDisplacementWindow,poissonLocalCenteredSwitchMeasure_eq_dirac_of_singleNearestSwitch hr hp,
    Measure.map_dirac' measurable_snd]

end NHBandPoisson.PlanarPoissonSample
