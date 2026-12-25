module

public import NHBandPoisson.FiniteSegmentWinnerStability

/-! In the absence of triple ties, every label that minimizes
distance on a segment has a strict witness. Endpoint ties are excluded. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def NoTripleEqualDistanceOnSegment {I : Type*} (x : I → ℂ) (r : ℝ) : Prop :=
  ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    ∀ t ∈ Icc 0 r, dist (x i) (t : ℂ) = dist (x j) (t : ℂ) →
      dist (x i) (t : ℂ) ≠ dist (x k) (t : ℂ)

set_option maxHeartbeats 9500000 in
theorem exists_strictNearestAt_of_mem_segmentWinnerLabels
    {I : Type*} [Finite I] {x : I → ℂ} {r : ℝ} (hr : 0 < r)
    (h0 : Injective (fun i ↦ dist (x i) (0 : ℂ)))
    (hR : Injective (fun i ↦ dist (x i) (r : ℂ)))
    (hTriple : NoTripleEqualDistanceOnSegment x r)
    (i : I) (hi : i ∈ segmentWinnerLabels x r) :
    ∃ s ∈ Icc 0 r, strictNearestAt x i s := by
  obtain ⟨t,ht,hMin⟩ := hi
  by_cases hs : strictNearestAt x i t
  · exact ⟨t,ht,hs⟩
  have hFind : ∃ j : I, j ≠ i ∧ dist (x j) (t : ℂ) ≤ dist (x i) (t : ℂ) := by
    simpa only [strictNearestAt,not_forall,not_imp,not_lt,exists_prop] using hs
  obtain ⟨j,hji,hJ⟩ := hFind
  have hIJ : dist (x i) (t : ℂ) = dist (x j) (t : ℂ) := le_antisymm (hMin j) hJ
  have ht₀ : 0 < t := by
    apply lt_of_le_of_ne ht.1
    intro hz
    have h : dist (x i) (0 : ℂ) = dist (x j) (0 : ℂ) := by
      simpa only [← hz,Complex.ofReal_zero] using hIJ
    exact hji (h0 h).symm
  have htr : t < r := by
    apply lt_of_le_of_ne ht.2
    intro he
    exact hji (hR (he ▸ hIJ)).symm
  let U : Set ℝ := ⋂ k : {k : I // k ≠ i ∧ k ≠ j},
    {s | dist (x i) (s : ℂ) < dist (x k) (s : ℂ)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun k ↦
    isOpen_lt (continuous_const.dist Complex.continuous_ofReal) (continuous_const.dist Complex.continuous_ofReal)
  have htU : t ∈ U := by
    apply mem_iInter.mpr
    intro k
    have hNe := hTriple i j k.val hji.symm k.property.1.symm k.property.2.symm t ht hIJ
    exact lt_of_le_of_ne (hMin k.val) hNe
  let q (s : ℝ) := dist (x i) (s : ℂ)^2-dist (x j) (s : ℂ)^2
  have hQ₀ : q 0 ≠ 0 := by
    intro h
    change dist (x i) ((0 : ℝ) : ℂ)^2-dist (x j) ((0 : ℝ) : ℂ)^2 = 0 at h
    rw [Complex.ofReal_zero] at h
    exact hji (h0 ((pow_left_inj₀ dist_nonneg dist_nonneg (by decide : (2 : ℕ) ≠ 0)).mp (sub_eq_zero.mp h))).symm
  have hQt : q t = 0 := by dsimp only [q]; rw [hIJ,sub_self]
  have hAff (s : ℝ) : r*q s = (r-s)*q 0+s*q r := by
    simpa only [q,Complex.ofReal_zero] using
      PlanarPoissonSample.dist_sq_difference_affine_on_real_line (x i) (x j) s r
  have hT := hAff t
  rw [hQt,mul_zero] at hT
  have hLin (s : ℝ) : r*q s = (s-t)*(q r-q 0) := by
    linear_combination hAff s - hT
  have hSlope : q r-q 0 ≠ 0 := by
    intro h
    have he := hLin 0
    rw [h,mul_zero] at he
    exact mul_ne_zero hr.ne' hQ₀ he
  have hClose : U ∩ Ioo 0 r ∈ 𝓝 t :=
    inter_mem (hU.mem_nhds htU) (Ioo_mem_nhds ht₀ htr)
  have hPick : ∃ s ∈ U ∩ Ioo 0 r, (s-t)*(q r-q 0) < 0 := by
    rcases lt_or_gt_of_ne hSlope with h | h
    · have h' : ∀ᶠ s in 𝓝[>] t, s ∈ U ∩ Ioo 0 r := nhdsWithin_le_nhds hClose
      obtain ⟨s,hs,hst⟩ := (h'.and (self_mem_nhdsWithin :
        ∀ᶠ s : ℝ in 𝓝[>] t, t < s)).exists
      exact ⟨s,hs,mul_neg_of_pos_of_neg (sub_pos.mpr hst) h⟩
    · have h' : ∀ᶠ s in 𝓝[<] t, s ∈ U ∩ Ioo 0 r := nhdsWithin_le_nhds hClose
      obtain ⟨s,hs,hst⟩ := (h'.and (self_mem_nhdsWithin :
        ∀ᶠ s : ℝ in 𝓝[<] t, s < t)).exists
      exact ⟨s,hs,mul_neg_of_neg_of_pos (sub_neg.mpr hst) h⟩
  obtain ⟨s,hs,hNeg⟩ := hPick
  have hsDiff : q s < 0 := neg_of_mul_neg_right (hLin s ▸ hNeg) hr.le
  refine ⟨s,Ioo_subset_Icc_self hs.2,fun k hki ↦ ?_⟩
  by_cases hkj : k = j
  · subst k
    exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (sub_neg.mp hsDiff)
  · exact mem_iInter.mp hs.1 ⟨k,hki,hkj⟩

end NHBandPoisson
