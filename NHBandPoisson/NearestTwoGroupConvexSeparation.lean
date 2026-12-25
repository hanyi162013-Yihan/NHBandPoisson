module

public import NHBandPoisson.NearestPartitionClosedHulls
public import Mathlib.Analysis.LocallyConvex.Separation

/-! A two-group coincidence has positive probability exactly when its
two convex hulls can be strictly separated by a perpendicular bisector. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Metric Set

namespace NHBandPoisson.PlanarPoissonSample

theorem exists_dist_bisector_of_realContinuousLinearMap (f : ℂ →L[ℝ] ℝ) (hf : f ≠ 0) (t : ℝ) :
    ∃ x y : ℂ, ∀ z, (dist x z < dist y z ↔ f z < t) ∧ (dist y z < dist x z ↔ t < f z) := by
  let a := f 1
  let b := f Complex.I
  let c := a^2 + b^2
  have hF (z : ℂ) : f z = a * z.re + b * z.im := by
    have hZ : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      apply Complex.ext <;> simp
    calc
      f z = f (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg f hZ.symm
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul, a, b]; ring
  have hc : 0 < c := by
    by_contra h
    have hC : a^2 + b^2 ≤ 0 := le_of_not_gt h
    have ha : a = 0 := by nlinarith only [hC, sq_nonneg b]
    have hb : b = 0 := by nlinarith only [hC, sq_nonneg a]
    apply hf
    ext z
    rw [hF z, ha, hb]
    simp
  let n : ℂ := ⟨a, b⟩
  let m : ℂ := ⟨t*a/c, t*b/c⟩
  let x := m - n
  let y := m + n
  have hC : (t*a/c)*a + (t*b/c)*b = t := by
    field_simp [hc.ne']
    dsimp [c]
  have hD (z : ℂ) : dist y z^2 - dist x z^2 = 4 * (t - f z) := by
    calc
      _ = 4 * ((t*a/c)*a + (t*b/c)*b - (a*z.re + b*z.im)) := by
        rw [sq_dist_difference_complex]
        simp only [x, y, m, n, Complex.sq_norm, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
        ring
      _ = _ := by rw [hC, hF]
  refine ⟨x, y, fun z ↦ ⟨?_, ?_⟩⟩
  · rw [← sq_lt_sq₀ dist_nonneg dist_nonneg]
    constructor <;> intro h <;> linarith only [h, hD z]
  · rw [← sq_lt_sq₀ dist_nonneg dist_nonneg]
    constructor <;> intro h <;> linarith only [h, hD z]

theorem exists_bisector_separates_compact_convex {S T : Set ℂ}
    (hS : Convex ℝ S) (hCS : IsCompact S) (hNeS : S.Nonempty)
    (hT : Convex ℝ T) (hCT : IsCompact T) (hNeT : T.Nonempty) (hDis : Disjoint S T) :
    ∃ x y : ℂ, (x, y) ∈ strictCompactPreference S ∧ (y, x) ∈ strictCompactPreference T := by
  obtain ⟨f, u, v, hU, huv, hV⟩ := geometric_hahn_banach_compact_closed hS hCS hT hCT.isClosed hDis
  have hf : f ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := hNeS
    obtain ⟨y, hy⟩ := hNeT
    have h0 := hU x hx
    have h1 := hV y hy
    simp only [he, zero_apply] at h0 h1
    linarith only [h0, huv, h1]
  let t := (u + v) / 2
  have ht₁ : u < t := by dsimp [t]; linarith
  have ht₂ : t < v := by dsimp [t]; linarith
  obtain ⟨x, y, hBis⟩ := exists_dist_bisector_of_realContinuousLinearMap f hf t
  exact ⟨x, y, fun c hc ↦ (hBis c).1.mpr ((hU c hc).trans ht₁),
    fun c hc ↦ (hBis c).2.mpr (ht₂.trans (hV c hc))⟩

set_option maxHeartbeats 10500000 in
theorem nearestTwoGroupEligible_nonempty_iff_disjoint_convexHulls {J : Type*} [Finite J]
    (a : J → ℂ) (q : J → Bool) (r : Bool → J) (hqr : RightInverse r q) :
    (nearestPartitionEligible a q).Nonempty ↔
      Disjoint (convexHull ℝ (nearestPartitionCenterSet a q false))
        (convexHull ℝ (nearestPartitionCenterSet a q true)) := by
  refine ⟨fun ⟨z, hz⟩ ↦ disjoint_convexHull_nearestPartitionCenterSet_of_memEligible a q hz (by decide), ?_⟩
  intro h
  let S := nearestPartitionCenterSet a q false
  let T := nearestPartitionCenterSet a q true
  have hFin (i : Bool) : (nearestPartitionCenterSet a q i).Finite := (toFinite _).image a
  have hMem (j : J) (i : Bool) (hj : q j = i) : a j ∈ convexHull ℝ (nearestPartitionCenterSet a q i) :=
    subset_convexHull ℝ _ ⟨j, hj, rfl⟩
  obtain ⟨x, y, hXS, hYT⟩ := exists_bisector_separates_compact_convex
    (convex_convexHull ℝ S) ((hFin false).isCompact_convexHull ℝ) ⟨_, hMem (r false) false (hqr false)⟩
    (convex_convexHull ℝ T) ((hFin true).isCompact_convexHull ℝ) ⟨_, hMem (r true) true (hqr true)⟩ h
  let z : Bool → ℂ := fun i ↦ if i then y else x
  refine ⟨z, fun j i hi ↦ ?_⟩
  cases hq : q j
  · have hi' : i = true := Bool.eq_true_of_ne_false (hq ▸ hi)
    rw [hi']
    change dist x (a j) < dist y (a j)
    exact hXS _ (hMem j false hq)
  · have hi' : i = false := Bool.eq_false_of_ne_true (hq ▸ hi)
    rw [hi']
    change dist y (a j) < dist x (a j)
    exact hYT _ (hMem j true hq)

theorem real_nearestTwoGroupEvent_pos_iff_disjoint_convexHulls {J : Type*} [Finite J]
    (a : J → ℂ) (q : J → Bool) (r : Bool → J) (hqr : RightInverse r q) :
    0 < law.real (nearestPartitionEvent a q r) ↔
      Disjoint (convexHull ℝ (nearestPartitionCenterSet a q false))
        (convexHull ℝ (nearestPartitionCenterSet a q true)) :=
  (real_nearestPartitionEvent_pos_iff a q r hqr).trans (nearestTwoGroupEligible_nonempty_iff_disjoint_convexHulls a q r hqr)

set_option maxHeartbeats 10500000 in
theorem real_nearestTwoGroupEvent_pos_iff_disjoint_closedHulls {J : Type*} [Countable J]
    (a : J → ℂ) (q : J → Bool) (r : Bool → J) (hqr : RightInverse r q) (hA : Bornology.IsBounded (range a)) :
    0 < law.real (nearestPartitionEvent a q r) ↔
      Disjoint (nearestPartitionClosedHull a q false) (nearestPartitionClosedHull a q true) := by
  rw [real_nearestPartitionEvent_pos_iff_closedHullEligible a q r hqr hA]
  let K := nearestPartitionClosedHull a q
  constructor
  · rintro ⟨z, hz⟩
    have h := (mem_nearestPartitionClosedHullEligible_iff a q z).mp hz
    refine disjoint_left.mpr fun c hc₀ hc₁ ↦ ?_
    have h₀ : dist (z false) c < dist (z true) c := h false true (by decide) c hc₀
    have h₁ : dist (z true) c < dist (z false) c := h true false (by decide) c hc₁
    exact h₀.not_gt h₁
  · intro h
    have hNe (i : Bool) : (K i).Nonempty :=
      ⟨a (r i), subset_closure (subset_convexHull ℝ _ ⟨r i, hqr i, rfl⟩)⟩
    have hConv (i : Bool) : Convex ℝ (K i) := (convex_convexHull ℝ _).closure
    obtain ⟨x, y, hX, hY⟩ := exists_bisector_separates_compact_convex
      (hConv false) (isCompact_nearestPartitionClosedHull a q hA false) (hNe false)
      (hConv true) (isCompact_nearestPartitionClosedHull a q hA true) (hNe true) h
    let z : Bool → ℂ := fun i ↦ if i then y else x
    refine ⟨z, (mem_nearestPartitionClosedHullEligible_iff a q z).mpr ?_⟩
    intro i k hk
    cases i <;> cases k <;> simp [z] at hk ⊢
    · exact hX
    · exact hY

end NHBandPoisson.PlanarPoissonSample
