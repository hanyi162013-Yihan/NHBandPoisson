module

public import NHBandPoisson.FiniteRankedReadoutVagueLimit

/-! When two selected points of the same finite configuration converge
to an isolated common atom of multiplicity one, they eventually coincide. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Classical

namespace NHBandPoisson

theorem exists_ball_mass_one_of_radialEnumeration {p : PlanarVagueMeasure} {v : ℕ → ℂ}
    (hOrder : StrictMono (fun q ↦ ‖v q‖))
    (hAtoms : p.measure = Measure.sum (fun j ↦ Measure.dirac (v j))) (q : ℕ) :
    ∃ r > 0, p.measure (ball (v q) r) = 1 ∧ p.measure (frontier (ball (v q) r)) = 0 := by
  obtain ⟨g, hg, hLo, hHi⟩ := PlanarPoissonSample.exists_pos_radialRank_gap hOrder q
  let r := g / 2
  have hr : 0 < r := half_pos hg
  have hIso (j : ℕ) (hj : j ≠ q) : r < dist (v j) (v q) := by
    have h := abs_norm_sub_norm_le (v j) (v q)
    rw [← dist_eq_norm] at h
    rcases lt_or_gt_of_ne hj with hlo | hhi
    · have hLb := hLo j hlo
      linarith only [hLb, neg_le_abs (‖v j‖ - ‖v q‖), h, hg, show r = g / 2 by rfl]
    · have hLb := hHi j hhi
      linarith only [hLb, le_abs_self (‖v j‖ - ‖v q‖), h, hg, show r = g / 2 by rfl]
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hAtoms, Measure.sum_apply _ measurableSet_ball, tsum_eq_single q]
    · exact Measure.dirac_apply_of_mem (mem_ball_self hr)
    · intro j hj
      rw [Measure.dirac_apply' _ measurableSet_ball]
      exact indicator_of_notMem (fun h ↦ (hIso j hj).not_gt (mem_ball.mp h)) _
  · apply measure_mono_null frontier_ball_subset_sphere
    rw [hAtoms, Measure.sum_apply _ isClosed_sphere.measurableSet]
    have h0 (j : ℕ) : Measure.dirac (v j) (sphere (v q) r) = 0 := by
      rw [Measure.dirac_apply' _ isClosed_sphere.measurableSet]
      apply indicator_of_notMem
      rw [mem_sphere]
      by_cases hj : j = q
      · rw [hj, dist_self]
        exact hr.ne
      · exact (hIso j hj).ne'
    simp_rw [h0, tsum_zero]

theorem eventually_finiteSelections_eq_iff_of_vague {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (x : ∀ n, I n → ℂ) {p : PlanarVagueMeasure}
    (hV : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite (x n)) atTop (𝓝 p))
    {u v : ℕ → ℂ} {z w : ℂ} (hU : Tendsto u atTop (𝓝 z)) (hW : Tendsto v atTop (𝓝 w))
    (hPoint : ∀ᶠ n in atTop, (∃ i, u n = x n i) ∧ (∃ i, v n = x n i))
    (hAtom : z = w → ∃ r > 0, p.measure (ball z r) = 1 ∧ p.measure (frontier (ball z r)) = 0) :
    ∀ᶠ n in atTop, u n = v n ↔ z = w := by
  by_cases hEq : z = w
  · obtain ⟨r, hr, h1, hFront⟩ := hAtom hEq
    have hCount := eventually_finitePointWindowCount_eq_of_vague x hV measurableSet_ball isBounded_ball hFront (k := 1) (by simpa using h1)
    have hIn : ball z r ∈ 𝓝 z := ball_mem_nhds _ hr
    have hInW : ball z r ∈ 𝓝 w := by rw [← hEq]; exact hIn
    filter_upwards [hCount, hU.eventually hIn, hW.eventually hInW, hPoint] with n hC hu hv hp
    obtain ⟨i, hi⟩ := hp.1
    obtain ⟨j, hj⟩ := hp.2
    rw [hi] at hu
    rw [hj] at hv
    let B := Finset.univ.filter (fun l ↦ x n l ∈ ball z r)
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (show B.card = 1 from hC)
    have hi' : i = k := Finset.mem_singleton.mp (hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    have hj' : j = k := Finset.mem_singleton.mp (hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    exact iff_of_true (hi.trans ((congrArg (x n) (hi'.trans hj'.symm)).trans hj.symm)) hEq
  · have hPos := (hU.dist hW).eventually (Ioi_mem_nhds (dist_pos.mpr hEq))
    exact hPos.mono fun n hn ↦ iff_of_false (dist_pos.mp hn) hEq

end NHBandPoisson
