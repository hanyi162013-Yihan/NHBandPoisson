module

public import NHBandPoisson.SegmentProperTiePairs

/-! For a finite family of points with finitely many nearest ties,
each tie comes from two distinct affine distance profiles. -/

@[expose] public section

noncomputable section

open Function Filter Metric Set
open scoped Topology

namespace NHBandPoisson

theorem dist_eq_at_real_of_re_eq_of_dist_eq {u v : ℂ} {t : ℝ}
    (hRe : v.re = u.re) (hEq : dist u (t : ℂ) = dist v (t : ℂ)) (s : ℝ) :
    dist u (s : ℂ) = dist v (s : ℂ) := by
  have h := dist_sq_diff_eq_realBisectorScore u v t
  have he := dist_sq_diff_eq_realBisectorScore u v s
  rw [hRe,sub_self,mul_zero,zero_mul] at h he
  rw [hEq,sub_self] at h
  apply (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : (2 : ℕ) ≠ 0)).mp
  linarith only [h,he]

theorem image_segmentProperTiePairs_subset {I : Type*} [LinearOrder I] (x : I → ℂ) (r : ℝ) :
    segmentPairTime x '' segmentProperTiePairs x r ⊆ nearestTieTimes x ∩ Ioo 0 r := by
  rintro _ ⟨⟨i,j⟩,⟨hij,hRe,hT,hMin⟩,rfl⟩
  exact ⟨⟨i,j,hij.ne,hMin,dist_eq_at_realBisectorTime hRe⟩,hT⟩

set_option maxHeartbeats 12000000 in
theorem image_segmentProperTiePairs_eq_of_finite {I : Type*} [Finite I] [LinearOrder I]
    (x : I → ℂ) (r : ℝ) (hFinite : (nearestTieTimes x ∩ Ioo 0 r).Finite) :
    segmentPairTime x '' segmentProperTiePairs x r = nearestTieTimes x ∩ Ioo 0 r := by
  refine Subset.antisymm (image_segmentProperTiePairs_subset x r) ?_
  rintro t ⟨⟨i,j,hij,hMin,hEq⟩,ht⟩
  have hGive (a b : I) (hab : a < b) (hRe : (x b).re ≠ (x a).re)
      (he : dist (x a) (t : ℂ) = dist (x b) (t : ℂ))
      (hM : ∀ q, dist (x a) (t : ℂ) ≤ dist (x q) (t : ℂ)) :
      t ∈ segmentPairTime x '' segmentProperTiePairs x r := by
    have hT : segmentPairTime x (a,b) = t := realBisectorTime_eq_of_dist_eq hRe he
    refine ⟨(a,b),⟨hab,hRe,?_⟩,hT⟩
    rw [hT]
    exact ⟨ht,hM⟩
  by_contra hMissing
  have hRe (k : I) (hk : dist (x i) (t : ℂ) = dist (x k) (t : ℂ)) : (x k).re = (x i).re := by
    have hMinK (q : I) := hk ▸ hMin q
    rcases lt_trichotomy i k with hik | rfl | hki
    · exact not_not.mp (fun hNe ↦ hMissing (hGive i k hik hNe hk hMin))
    · rfl
    · exact not_not.mp (fun hNe ↦ hMissing (hGive k i hki (Ne.symm hNe) hk.symm hMinK))
  let G (k : I) (s : ℝ) := dist (x k) (s : ℂ)
  have hG (k : I) : Continuous (G k) := continuous_const.dist Complex.continuous_ofReal
  have hNear (k : I) : ∀ᶠ s in 𝓝 t, G i s ≤ G k s := by
    rcases (hMin k).eq_or_lt with he | hlt
    · exact Eventually.of_forall fun s ↦ (dist_eq_at_real_of_re_eq_of_dist_eq (hRe k he) he s).le
    · exact (((hG i).continuousAt.eventually_lt (hG k).continuousAt hlt).mono fun _ h ↦ h.le)
  have hLocal : nearestTieTimes x ∩ Ioo 0 r ∈ 𝓝 t := by
    filter_upwards [eventually_all.mpr hNear,Ioo_mem_nhds ht.1 ht.2] with s hS hI
    exact ⟨⟨i,j,hij,hS,dist_eq_at_real_of_re_eq_of_dist_eq (hRe j hEq) hEq s⟩,hI⟩
  exact (infinite_of_mem_nhds t hLocal) hFinite

end NHBandPoisson
