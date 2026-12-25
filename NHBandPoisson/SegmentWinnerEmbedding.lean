module

public import NHBandPoisson.FiniteSegmentWinnerStability

/-! Restricting to an embedded family containing every competitive
point preserves the active labels and the actual tie times. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set

namespace NHBandPoisson

theorem segmentWinnerLabels_eq_image_of_far_outside
    {I J : Type*} (x : I → ℂ) (f : J ↪ I) (j₀ : J) (r : ℝ)
    (hFar : ∀ i ∉ range f, ∀ t ∈ Icc 0 r, dist (x (f j₀)) (t : ℂ) < dist (x i) (t : ℂ)) :
    segmentWinnerLabels x r = f '' segmentWinnerLabels (x ∘ f) r := by
  ext i
  constructor
  · rintro ⟨t,ht,hMin⟩
    have hRange : i ∈ range f := by
      by_contra hi
      exact (hFar i hi t ht).not_ge (hMin (f j₀))
    obtain ⟨j,rfl⟩ := hRange
    exact ⟨j,⟨t,ht,fun k ↦ hMin (f k)⟩,rfl⟩
  · rintro ⟨j,⟨t,ht,hMin⟩,rfl⟩
    refine ⟨t,ht,fun k ↦ ?_⟩
    by_cases hk : k ∈ range f
    · obtain ⟨l,rfl⟩ := hk
      exact hMin l
    · exact ((hMin j₀).trans_lt (hFar k hk t ht)).le

theorem nearestTieTimes_inter_Ioo_eq_of_far_outside
    {I J : Type*} (x : I → ℂ) (f : J ↪ I) (j₀ : J) (r : ℝ)
    (hFar : ∀ i ∉ range f, ∀ t ∈ Icc 0 r, dist (x (f j₀)) (t : ℂ) < dist (x i) (t : ℂ)) :
    nearestTieTimes x ∩ Ioo 0 r = nearestTieTimes (x ∘ f) ∩ Ioo 0 r := by
  ext t
  constructor
  · rintro ⟨⟨i,j,hNe,hMin,hEq⟩,ht⟩
    have hR (k : I) (hK : dist (x k) (t : ℂ) ≤ dist (x (f j₀)) (t : ℂ)) : k ∈ range f :=
      by_contra fun hk ↦ (hFar k hk t (Ioo_subset_Icc_self ht)).not_ge hK
    obtain ⟨i',rfl⟩ := hR i (hMin (f j₀))
    obtain ⟨j',rfl⟩ := hR j (hEq ▸ hMin (f j₀))
    exact ⟨⟨i',j',fun he ↦ hNe (congrArg f he),fun l ↦ hMin (f l),hEq⟩,ht⟩
  · rintro ⟨⟨i,j,hNe,hMin,hEq⟩,ht⟩
    refine ⟨⟨f i,f j,fun he ↦ hNe (f.injective he),?_,hEq⟩,ht⟩
    intro k
    by_cases hk : k ∈ range f
    · obtain ⟨l,rfl⟩ := hk
      exact hMin l
    · exact ((hMin j₀).trans_lt (hFar k hk t (Ioo_subset_Icc_self ht))).le

theorem measurable_ncard_segmentWinnerLabels {I : Type*} [Fintype I] (r : ℝ) :
    Measurable (fun x : I → ℂ ↦ (segmentWinnerLabels x r).ncard) := by
  classical
  have hEq (x : I → ℂ) : (segmentWinnerLabels x r).ncard =
      ∑ i : I, (if i ∈ segmentWinnerLabels x r then 1 else 0 : ℕ) := by
    rw [Finset.sum_boole]
    change (segmentWinnerLabels x r).ncard = (Finset.univ.filter (fun i ↦ i ∈ segmentWinnerLabels x r)).card
    rw [← ncard_coe_finset]
    congr 1
    ext i
    simp
  simp_rw [hEq]
  exact Finset.measurable_fun_sum _ (fun i _ ↦
    Measurable.ite (isClosed_mem_segmentWinnerLabels r i).measurableSet measurable_const measurable_const)

end NHBandPoisson
