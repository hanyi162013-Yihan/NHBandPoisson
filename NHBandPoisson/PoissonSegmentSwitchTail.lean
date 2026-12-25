module

public import NHBandPoisson.PoissonSegmentSwitchVoid
public import NHBandPoisson.PoissonBoundedNearestRangeTail

/-! A nearest atom cannot leave and return along a line. Thus the
number of changes is bounded by the number of distinct nearby winners. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem adjacentChangeCount_succ_eq_card_range_of_contiguous
    {X : Type*} [DecidableEq X] (f : ℕ → X) (m : ℕ)
    (h : ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ m → f i = f k → f j = f i) :
    (∑ i ∈ Finset.range m, if f i ≠ f (i+1) then 1 else 0 : ℕ)+1 =
      ((Finset.range (m+1)).image f).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hPrev := ih (fun i j k hi hj hk ↦ h i j k hi hj (hk.trans (Nat.le_succ _)))
    rw [Finset.sum_range_succ, (Finset.range_add_one (n := m+1)), Finset.image_insert]
    by_cases he : f m = f (m+1)
    · have hm : f (m+1) ∈ (Finset.range (m+1)).image f :=
        Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (Nat.lt_succ_self _),he⟩
      rw [ite_eq_right (not_not.mpr he), add_zero, Finset.card_insert_of_mem hm]
      exact hPrev
    · have hm : f (m+1) ∉ (Finset.range (m+1)).image f := by
        rintro hm
        obtain ⟨i,hi,hiEq⟩ := Finset.mem_image.mp hm
        have hiM : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact he ((h i m (m+1) hiM (Nat.le_succ _) le_rfl hiEq).trans hiEq)
      rw [ite_eq_left he, Finset.card_insert_of_notMem hm, hPrev]

namespace PlanarPoissonSample

private theorem ae_nearestAtomAt_dyadic_contiguous (a b : ℂ) (n i j k : ℕ)
    (hij : i ≤ j) (hjk : j ≤ k) :
    ∀ᵐ p ∂law, nearestAtomAt (dyadicSegmentCenter a b n i) p = nearestAtomAt (dyadicSegmentCenter a b n k) p →
      nearestAtomAt (dyadicSegmentCenter a b n j) p = nearestAtomAt (dyadicSegmentCenter a b n i) p := by
  rcases eq_or_lt_of_le (hij.trans hjk) with h | h
  · have h' : j = i := by omega
    subst j
    exact ae_of_all _ fun _ _ ↦ rfl
  let s := ((j : ℝ)-(i : ℝ))/((k : ℝ)-(i : ℝ))
  have hDen : 0 < (k : ℝ)-(i : ℝ) := sub_pos.mpr (by exact_mod_cast h)
  have hNum : 0 ≤ (j : ℝ)-(i : ℝ) := sub_nonneg.mpr (by exact_mod_cast hij)
  have hs : s ∈ Icc 0 1 := ⟨div_nonneg hNum hDen.le,
    (div_le_one hDen).mpr (sub_le_sub_right (by exact_mod_cast hjk) _)⟩
  have hEq : dyadicSegmentCenter a b n i + (s : ℂ)*
      (dyadicSegmentCenter a b n k - dyadicSegmentCenter a b n i) = dyadicSegmentCenter a b n j := by
    have hScalar : (i : ℝ)/(2:ℝ)^n + s*((k : ℝ)/(2:ℝ)^n - (i : ℝ)/(2:ℝ)^n) =
        (j : ℝ)/(2:ℝ)^n := by
      dsimp only [s]
      field_simp [hDen.ne']
      ring
    have hc := congrArg Complex.ofReal hScalar
    push_cast at hc
    unfold dyadicSegmentCenter
    rw [show (a + ((k : ℝ) / (2:ℝ)^n : ℝ) * (b-a)) -
        (a + ((i : ℝ) / (2:ℝ)^n : ℝ) * (b-a)) =
        ((((k : ℝ)/(2:ℝ)^n - (i : ℝ)/(2:ℝ)^n : ℝ)) : ℂ)*(b-a) by push_cast; ring]
    rw [← mul_assoc, add_assoc, ← add_mul]
    push_cast
    rw [hc]
  have hu := ae_nearestAtomAt_segment_of_eq_endpoints
    (dyadicSegmentCenter a b n i) (dyadicSegmentCenter a b n k) hs
  rw [hEq] at hu
  exact hu

theorem ae_dyadicNearestSwitchCount_succ_eq_card_winners (a b : ℂ) :
    ∀ᵐ p ∂law, ∀ n, dyadicNearestSwitchCount a b n p+1 =
      ((Finset.range (2^n+1)).image (fun i ↦ nearestAtomAt (dyadicSegmentCenter a b n i) p)).card := by
  have hAll : ∀ᵐ p ∂law, ∀ n i j k : ℕ, i ≤ j → j ≤ k →
      nearestAtomAt (dyadicSegmentCenter a b n i) p = nearestAtomAt (dyadicSegmentCenter a b n k) p →
      nearestAtomAt (dyadicSegmentCenter a b n j) p = nearestAtomAt (dyadicSegmentCenter a b n i) p := by
    refine ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ ?_
    by_cases h : i ≤ j ∧ j ≤ k
    · exact (ae_nearestAtomAt_dyadic_contiguous a b n i j k h.1 h.2).mono fun _ hp _ _ ↦ hp
    · exact ae_of_all _ fun _ hi hj ↦ (h ⟨hi,hj⟩).elim
  filter_upwards [hAll] with p hp n
  exact adjacentChangeCount_succ_eq_card_range_of_contiguous
    (fun i ↦ nearestAtomAt (dyadicSegmentCenter a b n i) p) (2^n)
    (fun i j k hi hj _ ↦ hp n i j k hi hj)

theorem real_segmentNearestSwitchInteger_ge_le_exponential {r : ℝ} (hr : 0 ≤ r)
    (k : ℕ) (hk : 64*Real.pi*r^2 ≤ (k+1 : ℕ)) :
    law.real {p | k ≤ segmentNearestSwitchInteger 0 (r : ℂ) p} ≤
      Real.exp (-((k+1 : ℕ) : ℝ)/16) + Real.exp (-((k+1 : ℕ) : ℝ)/2) := by
  let J := {j : ℕ × ℕ // j.2 ≤ 2^j.1}
  let a (j : J) := dyadicSegmentCenter 0 (r : ℂ) j.val.1 j.val.2
  have hA (j : J) : ‖a j‖ ≤ r := by
    have hFrac : (j.val.2 : ℝ)/(2:ℝ)^j.val.1 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast j.property)
    simp only [a,dyadicSegmentCenter,sub_zero,zero_add,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hr,Real.norm_of_nonneg (by positivity : 0 ≤ (j.val.2 : ℝ)/(2:ℝ)^j.val.1)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hFrac hr
  have hSub : ∀ᵐ p ∂law, p ∈ {p | k ≤ segmentNearestSwitchInteger 0 (r : ℂ) p} →
      p ∈ {p | k+1 ≤ (boundedNearestRange a p).ncard} := by
    filter_upwards [ae_eventually_eq_segmentNearestSwitchInteger 0 (r : ℂ),
      ae_dyadicNearestSwitchCount_succ_eq_card_winners 0 (r : ℂ),
      ae_boundedNearestRange_finite_and_ncard_le a hA] with p hStable hCard hRange hp
    obtain ⟨n,hn⟩ := hStable.exists
    let T := (Finset.range (2^n+1)).image (fun i ↦ nearestAtomAt (dyadicSegmentCenter 0 (r : ℂ) n i) p)
    have hSet : (↑T : Set ℂ) ⊆ boundedNearestRange a p := by
      intro z hz
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (show z ∈ T from hz)
      exact ⟨⟨(n,i),Nat.le_of_lt_succ (Finset.mem_range.mp hi)⟩,he⟩
    have hp' : k ≤ segmentNearestSwitchInteger 0 (r : ℂ) p := hp
    have hB := ncard_le_ncard hSet hRange.1
    rw [ncard_coe_finset] at hB
    change k+1 ≤ (boundedNearestRange a p).ncard
    exact (Nat.add_le_add_right hp' 1).trans ((congrArg (· + 1) hn.symm).le.trans
      (((hCard n).le).trans hB))
  exact (ENNReal.toReal_mono (measure_ne_top law _) (measure_mono_ae hSub)).trans
    (real_law_boundedNearestRange_ncard_ge_le_exponential a hr hA (k+1) hk)

end PlanarPoissonSample

end NHBandPoisson
