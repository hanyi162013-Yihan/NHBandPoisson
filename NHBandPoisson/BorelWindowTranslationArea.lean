module

public import NHBandPoisson.BorelWindowDilationArea
public import NHBandPoisson.RecenteredWindowConfigurationLaw

/-! Bounded Borel windows vary continuously in area under translations,
including windows with a boundary of positive area. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

theorem isBounded_translatedWindow (a : ℂ) {B : Set ℂ} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (translatedWindow a B) := by
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : ℂ)
  exact isBounded_translatedWindow_of_closedBall a hr

theorem volumeReal_translatedWindow (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    volume.real (translatedWindow a B) = volume.real B := by
  rw [measureReal_def, volume_translatedWindow a hB]
  rfl

set_option maxHeartbeats 4700000 in
theorem tendsto_volumeReal_translatedWindow_symmDiff_of_nullFrontier
    {a : ℂ} {d : ℕ → ℂ} (hd : Tendsto d atTop (𝓝 a))
    {B : Set ℂ} (hB : Bornology.IsBounded B) (hNull : volume (frontier B) = 0) :
    Tendsto (fun n ↦ volume.real (translatedWindow (d n) B ∆ translatedWindow a B)) atTop (𝓝 0) := by
  let C := translatedWindow a B
  have hC : Bornology.IsBounded C := isBounded_translatedWindow a hB
  have hNullC : volume (frontier C) = 0 := by
    rw [frontier_translatedWindow, volume_translatedWindow a isClosed_frontier.measurableSet, hNull]
  let r (j : ℕ) := (1 / 2 : ℝ) ^ j
  have hr j : 0 < r j := by unfold r; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hThick := tendsto_volumeReal_frontier_thickening hC hNullC hr hr₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := ((tendsto_order.mp hThick).2 ε hε).exists
  have hFin : (volume : Measure ℂ) (thickening (r j) (frontier C)) ≠ ∞ := by
    have h := (hC.closure.subset frontier_subset_closure).thickening (δ := r j)
    exact measure_ne_top_of_subset subset_closure h.isCompact_closure.measure_lt_top.ne
  filter_upwards [Metric.tendsto_nhds.mp hd (r j) (hr j)] with n hn
  have hSub : translatedWindow (d n) B ∆ C ⊆ thickening (r j) (frontier C) := by
    intro x hx
    let y := x + (a - d n)
    have hy : y ∈ ball x (r j) := by
      rw [mem_ball, dist_eq_norm]
      change ‖x + (a - d n) - x‖ < r j
      rw [add_sub_cancel_left, ← dist_eq_norm, dist_comm]
      exact hn
    have hM : x ∈ translatedWindow (d n) B ↔ y ∈ C := by
      simp only [C, translatedWindow_eq_preimage, mem_preimage]
      rw [show y - a = x - d n by unfold y; abel]
    by_contra hx'
    have h := mem_window_iff_in_ball_outside_frontier_thickening (hr j) hx' y hy
    rcases mem_symmDiff.mp hx with hu | hu
    · exact hu.2 (h.mp (hM.mp hu.1))
    · exact hu.2 (hM.mpr (h.mpr hu.1))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hSub hFin).trans_lt hj

set_option maxHeartbeats 5200000 in
theorem tendsto_volumeReal_translatedWindow_symmDiff
    {a : ℂ} {d : ℕ → ℂ} (hd : Tendsto d atTop (𝓝 a))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    Tendsto (fun n ↦ volume.real (translatedWindow (d n) B ∆ translatedWindow a B)) atTop (𝓝 0) := by
  obtain ⟨K, hBK⟩ := hBb.subset_closedBall (0 : ℂ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / 4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D, hD, hNull, _, hErr⟩ := exists_compact_areaNullFrontier_symmDiff_closedBall_lt hB hBK
    (ENNReal.ofReal_ne_zero_iff.mpr hη)
  have hErr' : volume.real (B ∆ D) ≤ η := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hη.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hErr.le
  have hSmall := tendsto_volumeReal_translatedWindow_symmDiff_of_nullFrontier hd hD.isBounded hNull
  filter_upwards [(tendsto_order.mp hSmall).2 (ε / 2) (half_pos hε)] with n hn
  let U := translatedWindow (d n) B ∆ translatedWindow (d n) D
  let V := translatedWindow (d n) D ∆ translatedWindow a D
  let S := translatedWindow a D ∆ translatedWindow a B
  have hU : volume.real U ≤ η := by
    change volume.real (translatedWindow (d n) B ∆ translatedWindow (d n) D) ≤ _
    rw [← translatedWindow_symmDiff, volumeReal_translatedWindow _ (hB.symmDiff hD.measurableSet)]
    exact hErr'
  have hS : volume.real S ≤ η := by
    change volume.real (translatedWindow a D ∆ translatedWindow a B) ≤ _
    rw [← translatedWindow_symmDiff, volumeReal_translatedWindow _ (hD.measurableSet.symmDiff hB), symmDiff_comm]
    exact hErr'
  have hSub : translatedWindow (d n) B ∆ translatedWindow a B ⊆ U ∪ (V ∪ S) :=
    (symmDiff_triangle _ _ _).trans (union_subset_union_right _ (symmDiff_triangle _ _ _))
  have hBound (x y : ℂ) {E F : Set ℂ} (hE : Bornology.IsBounded E) (hF : Bornology.IsBounded F) :
      Bornology.IsBounded (translatedWindow x E ∆ translatedWindow y F) :=
    ((isBounded_translatedWindow x hE).union (isBounded_translatedWindow y hF)).subset symmDiff_subset_union
  have hFin : (volume : Measure ℂ) (U ∪ (V ∪ S)) ≠ ∞ := by
    have h : Bornology.IsBounded (U ∪ (V ∪ S)) :=
      (hBound _ _ hBb hD.isBounded).union ((hBound _ _ hD.isBounded hD.isBounded).union (hBound _ _ hD.isBounded hBb))
    exact measure_ne_top_of_subset subset_closure h.isCompact_closure.measure_lt_top.ne
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc
    _ ≤ volume.real (U ∪ (V ∪ S)) := measureReal_mono hSub hFin
    _ ≤ volume.real U + (volume.real V + volume.real S) :=
      (measureReal_union_le U _).trans (add_le_add le_rfl (measureReal_union_le V S))
    _ < ε := by
      dsimp only [η] at hU hS
      linarith only [hU, show volume.real V < ε / 2 from hn, hS]

end NHBandPoisson
