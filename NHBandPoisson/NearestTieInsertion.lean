module

public import NHBandPoisson.RealBisectorOrder

/-! Two competitors determine the switch time when every other point
is strictly dominated. Inserting a strictly dominated point preserves
the entire set of nearest ties. -/

@[expose] public section

open Metric Set

namespace NHBandPoisson

theorem dist_lt_at_real_of_lt_of_re_le {u v : ℂ} {a t : ℝ}
    (hRe : u.re ≤ v.re) (ha : dist u (a : ℂ) < dist v (a : ℂ)) (ht : t ≤ a) :
    dist u (t : ℂ) < dist v (t : ℂ) := by
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  apply sub_neg.mp
  have hA := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr ha)
  rw [dist_sq_diff_eq_realBisectorScore] at hA ⊢
  have hProduct := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hRe) (sub_nonpos.mpr ht)
  nlinarith only [hA,hProduct]

theorem dist_lt_at_real_of_lt_of_le_re {u v : ℂ} {a t : ℝ}
    (hRe : v.re ≤ u.re) (ha : dist u (a : ℂ) < dist v (a : ℂ)) (ht : a ≤ t) :
    dist u (t : ℂ) < dist v (t : ℂ) := by
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  apply sub_neg.mp
  have hA := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr ha)
  rw [dist_sq_diff_eq_realBisectorScore] at hA ⊢
  have hProduct := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hRe) (sub_nonneg.mpr ht)
  nlinarith only [hA,hProduct]

theorem dist_lt_at_real_of_lt_endpoints {u v : ℂ} {a b t : ℝ}
    (ha : dist u (a : ℂ) < dist v (a : ℂ)) (hb : dist u (b : ℂ) < dist v (b : ℂ))
    (ht : t ∈ Icc a b) : dist u (t : ℂ) < dist v (t : ℂ) := by
  rcases le_total u.re v.re with h | h
  · exact dist_lt_at_real_of_lt_of_re_le h hb ht.2
  · exact dist_lt_at_real_of_lt_of_le_re h ha ht.1

theorem mem_nearestTieTimes_iff_of_two_competitors {I : Type*} {x : I → ℂ}
    {i j : I} (hij : i ≠ j) {t : ℝ}
    (hFar : ∀ k, k ≠ i → k ≠ j →
      dist (x i) (t : ℂ) < dist (x k) (t : ℂ) ∨
      dist (x j) (t : ℂ) < dist (x k) (t : ℂ)) :
    t ∈ nearestTieTimes x ↔ dist (x i) (t : ℂ) = dist (x j) (t : ℂ) := by
  have hTwo {k : I} (hk : ∀ l, dist (x k) (t : ℂ) ≤ dist (x l) (t : ℂ)) :
      k = i ∨ k = j := by
    by_contra! h
    rcases hFar k h.1 h.2 with hi | hj
    · exact hi.not_ge (hk i)
    · exact hj.not_ge (hk j)
  constructor
  · rintro ⟨k,l,hkl,hMin,hEq⟩
    have hMin' (q : I) := hEq ▸ hMin q
    rcases hTwo hMin with rfl | rfl <;> rcases hTwo hMin' with rfl | rfl
    · exact (hkl rfl).elim
    · exact hEq
    · exact hEq.symm
    · exact (hkl rfl).elim
  · intro h
    refine ⟨i,j,hij,fun k ↦ ?_,h⟩
    by_cases hi : k = i
    · simp [hi]
    by_cases hj : k = j
    · rw [hj,h]
    rcases hFar k hi hj with hk | hk
    · exact hk.le
    · exact (h.trans_lt hk).le

theorem nearestTieTimes_inter_Icc_eq_singleton_of_two_competitors {I : Type*} {x : I → ℂ}
    {i j : I} {a b : ℝ} (hab : a < b)
    (ha : dist (x i) (a : ℂ) < dist (x j) (a : ℂ))
    (hb : dist (x j) (b : ℂ) < dist (x i) (b : ℂ))
    (hFar : ∀ t ∈ Icc a b, ∀ k, k ≠ i → k ≠ j →
      dist (x i) (t : ℂ) < dist (x k) (t : ℂ) ∨
      dist (x j) (t : ℂ) < dist (x k) (t : ℂ)) :
    nearestTieTimes x ∩ Icc a b = {realBisectorTime (x i,x j)} ∧
      realBisectorTime (x i,x j) ∈ Ioo a b := by
  have hRe := re_lt_of_strict_distance_exchange hab ha hb
  have hij : i ≠ j := fun h ↦ hRe.ne (congrArg (fun k ↦ (x k).re) h)
  have hStart : a < realBisectorTime (x i,x j) := by
    by_contra! h
    rcases h.eq_or_lt with hEq | hLt
    · exact ha.ne (hEq ▸ dist_eq_at_realBisectorTime hRe.ne')
    · exact ha.not_ge (dist_lt_right_of_realBisectorTime hRe hLt).le
  have hEnd : realBisectorTime (x i,x j) < b := by
    by_contra! h
    rcases h.eq_or_lt with hEq | hLt
    · exact hb.ne (hEq ▸ (dist_eq_at_realBisectorTime hRe.ne').symm)
    · exact hb.not_ge (dist_lt_left_of_realBisectorTime hRe hLt).le
  refine ⟨?_,hStart,hEnd⟩
  ext t
  constructor
  · rintro ⟨hTie,ht⟩
    exact (realBisectorTime_eq_of_dist_eq hRe.ne'
      ((mem_nearestTieTimes_iff_of_two_competitors hij (hFar t ht)).mp hTie)).symm
  · intro ht
    rw [mem_singleton_iff.mp ht]
    have hIcc : realBisectorTime (x i,x j) ∈ Icc a b := ⟨hStart.le,hEnd.le⟩
    exact ⟨(mem_nearestTieTimes_iff_of_two_competitors hij (hFar _ hIcc)).mpr
      (dist_eq_at_realBisectorTime hRe.ne'),hIcc⟩

theorem mem_nearestTieTimes_option_elim_iff_of_dominated {I : Type*} (x : I → ℂ)
    {u : ℂ} {t : ℝ} (h : ∃ i, dist (x i) (t : ℂ) < dist u (t : ℂ)) :
    t ∈ nearestTieTimes (fun k : Option I ↦ k.elim u x) ↔ t ∈ nearestTieTimes x := by
  obtain ⟨i,hi⟩ := h
  constructor
  · rintro ⟨j,k,hjk,hMin,hEq⟩
    cases j with
    | none => exact (hi.not_ge (hMin (some i))).elim
    | some j =>
      cases k with
      | none => exact (hi.not_ge (hEq ▸ hMin (some i))).elim
      | some k => exact ⟨j,k,fun h ↦ hjk (congrArg some h),fun l ↦ hMin (some l),hEq⟩
  · rintro ⟨j,k,hjk,hMin,hEq⟩
    refine ⟨some j,some k,fun h ↦ hjk (Option.some.inj h),?_,hEq⟩
    intro l
    cases l with
    | none => exact ((hMin i).trans_lt hi).le
    | some l => exact hMin l

end NHBandPoisson
