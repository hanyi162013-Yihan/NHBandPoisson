module

public import NHBandPoisson.PoissonSegmentSwitchVoid

/-! More than one observed nearest change on a short segment forces
three Poisson atoms to be close to the first radial rank. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_dyadicNearestSwitchCount_le_one_of_singleSwitch {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂law, p ∈ distinctNearestPairEvent 0 (r : ℂ) → singleNearestSwitch r p →
      ∀ n, dyadicNearestSwitchCount 0 (r : ℂ) n p ≤ 1 := by
  let c (n i : ℕ) := dyadicSegmentCenter 0 (r : ℂ) n i
  let t (n i : ℕ) := ((i : ℝ)/(2:ℝ)^n)*r
  have hCenter (n i : ℕ) : c n i = (t n i : ℂ) := by
    simp [c, t, dyadicSegmentCenter]
  have ht (n i : ℕ) (hi : i ≤ 2^n) : t n i ∈ Icc 0 r := by
    have h : (i : ℝ)/(2:ℝ)^n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hi)
    exact ⟨by unfold t; positivity, by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h hr.le⟩
  have hTMono (n : ℕ) : Monotone (t n) := by
    intro i j h
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)) hr.le
  have hRank : ∀ᵐ p ∂law, ∀ n i : ℕ, Injective (fun j ↦ dist (radialSpectralPoint p j) (c n i)) ∧
      Tendsto (fun j ↦ dist (radialSpectralPoint p j) (c n i)) atTop atTop :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
      (ae_distinct_radialSpectralPoint_distances (c n i)).and (ae_tendsto_radialSpectralPoint_dist_atTop (c n i))
  filter_upwards [hRank] with p hp hE hS n
  let u := nearestAtomAt 0 p
  let v := nearestAtomAt (r : ℂ) p
  let w (i : ℕ) := nearestAtomAt (c n i) p
  let d := r*pairBisectorFraction r (u,v)
  have hNe : u ≠ v := hE
  have hRange (q : ℂ) : nearestAtomAt q p ∈ range (radialSpectralPoint p) := by
    rw [nearestAtomAt_eq_radialSpectralPoint_label]
    exact mem_range_self _
  have hMin (i : ℕ) {q : ℂ} (hq : q ∈ range (radialSpectralPoint p)) (hne : w i ≠ q) :
      dist (w i) (t n i : ℂ) < dist q (t n i : ℂ) := by
    obtain ⟨j,rfl⟩ := hq
    rw [← hCenter n i]
    exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint (c n i) p (hp n i).1 (hp n i).2 _ hne
  have hSides (i : ℕ) (hi : i ≤ 2^n) :
      (dist u (t n i : ℂ) < dist v (t n i : ℂ) ↔ t n i < d) ∧
        (dist v (t n i : ℂ) < dist u (t n i : ℂ) ↔ d < t n i) ∧
        ∀ j, radialSpectralPoint p j ≠ u → radialSpectralPoint p j ≠ v →
          min (dist u (t n i : ℂ)) (dist v (t n i : ℂ)) < dist (radialSpectralPoint p j) (t n i : ℂ) :=
    hS.2.2 (t n i) (ht n i hi)
  have hIn (i : ℕ) (hi : i ≤ 2^n) : w i = u ∨ w i = v := by
    by_contra! h
    obtain ⟨j,hj⟩ := hRange (c n i)
    have hOther := (hSides i hi).2.2 j (hj.symm ▸ h.1) (hj.symm ▸ h.2)
    have hU := hMin i (hRange 0) h.1
    have hV := hMin i (hRange (r : ℂ)) h.2
    rw [show radialSpectralPoint p j = w i from hj] at hOther
    exact hOther.not_gt (lt_min hU hV)
  have hNoReturn {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2^n) (hiV : w i = v) (hjU : w j = u) : False := by
    have hi := hij.trans hj
    have hDistV := hMin i (hRange 0) (hiV ▸ hNe.symm)
    have hDistU := hMin j (hRange (r : ℂ)) (hjU ▸ hNe)
    rw [hiV] at hDistV
    rw [hjU] at hDistU
    exact ((hSides j hj).1.mp hDistU).not_ge
      (((hSides i hi).2.1.mp hDistV).le.trans (hTMono n hij))
  have hEdge {i : ℕ} (hi : i < 2^n) (hne : w i ≠ w (i+1)) : w i = u ∧ w (i+1) = v := by
    have hi' : i+1 ≤ 2^n := hi
    have ha : w i = u := by
      rcases hIn i hi.le with h | h
      · exact h
      · rcases hIn (i+1) hi' with hx | hx
        · exact (hNoReturn (Nat.le_succ _) hi' h hx).elim
        · exact (hne (h.trans hx.symm)).elim
    refine ⟨ha,?_⟩
    rcases hIn (i+1) hi' with h | h
    · exact (hne (ha.trans h.symm)).elim
    · exact h
  change (∑ i ∈ Finset.range (2^n), if w i ≠ w (i+1) then 1 else 0 : ℕ) ≤ 1
  rw [Finset.sum_boole]
  change (Finset.filter (fun i ↦ w i ≠ w (i+1)) (Finset.range (2^n))).card ≤ 1
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  have hiB := Finset.mem_range.mp hi
  have hjB := Finset.mem_range.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact (hNoReturn (by omega : i+1 ≤ j) hjB.le (hEdge hiB hi').2 (hEdge hjB hj').1).elim
  · exact h
  · exact (hNoReturn (by omega : j+1 ≤ i) hiB.le (hEdge hjB hj').2 (hEdge hiB hi').1).elim

theorem real_segmentNearestSwitchInteger_two_le {r : ℝ} (hr : 0 < r) (h₁ : r ≤ 1) :
    law.real {p | 2 ≤ segmentNearestSwitchInteger 0 (r : ℂ) p} ≤ 160*Real.pi^2*r^2 := by
  have hSub : ∀ᵐ p ∂law, p ∈ {p | 2 ≤ segmentNearestSwitchInteger 0 (r : ℂ) p} → p ∈ thirdRadialNearEvent r := by
    filter_upwards [ae_eventually_eq_segmentNearestSwitchInteger 0 (r : ℂ),
      ae_segmentNearestSwitchInteger_eq_zero_iff 0 (r : ℂ),
      ae_singleNearestSwitch_of_distinct_of_not_thirdRadialNear hr,
      ae_dyadicNearestSwitchCount_le_one_of_singleSwitch hr] with p hStable hZero hGeom hCount hp
    by_contra hBad
    have hp' : 2 ≤ segmentNearestSwitchInteger 0 (r : ℂ) p := hp
    have hDiff : p ∈ distinctNearestPairEvent 0 (r : ℂ) := by
      intro h
      exact (show segmentNearestSwitchInteger 0 (r : ℂ) p ≠ 0 by omega) (hZero.mpr h)
    have hLe := hCount hDiff (hGeom hDiff hBad)
    obtain ⟨n,hn⟩ := hStable.exists
    have h := hLe n
    rw [hn] at h
    omega
  exact (ENNReal.toReal_mono (measure_ne_top law _) (measure_mono_ae hSub)).trans
    (real_thirdRadialNearEvent_le hr.le h₁)

end NHBandPoisson.PlanarPoissonSample
