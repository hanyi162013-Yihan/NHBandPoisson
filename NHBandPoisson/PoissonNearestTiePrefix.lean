module

public import NHBandPoisson.FiniteNearestTieTimes
public import NHBandPoisson.PoissonBoundedNearestRange

/-! A deterministic radial prefix captures all competitors on a
bounded segment once its tail is outside the uniform competitor radius. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set

namespace NHBandPoisson

theorem dist_lt_of_norm_gap_on_segment {u v : ℂ} {r t : ℝ}
    (ht : t ∈ Icc 0 r) (hFar : ‖u‖+2*r < ‖v‖) :
    dist u (t : ℂ) < dist v (t : ℂ) := by
  have hu := dist_triangle u 0 (t : ℂ)
  have hv := dist_triangle v (t : ℂ) 0
  rw [dist_zero_right,dist_zero_left,Complex.norm_real,Real.norm_of_nonneg ht.1] at hu
  rw [dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg ht.1] at hv
  linarith only [hu,hv,hFar,ht.2]

theorem nearestTieTimes_inter_Ioo_eq_radialPrefix
    (x : ℕ → ℂ) (m : ℕ) (hm : 0 < m) (r : ℝ)
    (hFar : ∀ t ∈ Icc 0 r, ∀ j, m ≤ j → dist (x 0) (t : ℂ) < dist (x j) (t : ℂ)) :
    nearestTieTimes x ∩ Ioo 0 r = nearestTieTimes (fun i : Fin m ↦ x i.val) ∩ Ioo 0 r := by
  ext t
  constructor
  · rintro ⟨⟨i,j,hne,hMin,hTie⟩,ht⟩
    have hi : i < m := by
      by_contra! hi
      exact (hFar t (Ioo_subset_Icc_self ht) i hi).not_ge (hMin 0)
    have hj : j < m := by
      by_contra! hj
      exact (hFar t (Ioo_subset_Icc_self ht) j hj).not_ge (hTie ▸ hMin 0)
    exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩,fun he ↦ hne (congrArg Fin.val he),fun k ↦ hMin k.val,hTie⟩,ht⟩
  · rintro ⟨⟨i,j,hne,hMin,hTie⟩,ht⟩
    refine ⟨⟨i.val,j.val,fun he ↦ hne (Fin.ext he),?_,hTie⟩,ht⟩
    intro k
    by_cases hk : k < m
    · exact hMin ⟨k,hk⟩
    · exact (hMin ⟨0,hm⟩).trans (hFar t (Ioo_subset_Icc_self ht) k (le_of_not_gt hk)).le

namespace PlanarPoissonSample

theorem ae_exists_radialPrefix_norm_far (r : ℝ) :
    ∀ᵐ p ∂law, ∃ m : ℕ, 0 < m ∧ ∀ j, m ≤ j →
      ‖radialSpectralPoint p 0‖+2*r < ‖radialSpectralPoint p j‖ := by
  filter_upwards [ae_tendsto_radialSpectralPoint_dist_atTop 0] with p hp
  have hBound : ∀ᶠ j in atTop, ‖radialSpectralPoint p 0‖+2*r < dist (radialSpectralPoint p j) 0 :=
    hp.eventually (eventually_gt_atTop _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hBound
  exact ⟨N+1,Nat.succ_pos _,fun j hj ↦ by simpa only [dist_zero_right] using hN j (by omega)⟩

theorem ae_exists_radialPrefix_far_on_segment {r : ℝ} (_hr : 0 ≤ r) :
    ∀ᵐ p ∂law, ∃ m : ℕ, 0 < m ∧ ∀ t ∈ Icc 0 r, ∀ j, m ≤ j →
      dist (radialSpectralPoint p 0) (t : ℂ) < dist (radialSpectralPoint p j) (t : ℂ) := by
  filter_upwards [ae_exists_radialPrefix_norm_far r] with p ⟨m,hm,hFar⟩
  exact ⟨m,hm,fun _ ht j hj ↦ dist_lt_of_norm_gap_on_segment ht (hFar j hj)⟩

def segmentNearestTieTimes (r : ℝ) (p : State) : Set ℝ :=
  nearestTieTimes (radialSpectralPoint p) ∩ Ioo 0 r

theorem ae_segmentNearestTieTimes_finite {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ p ∂law, (segmentNearestTieTimes r p).Finite := by
  filter_upwards [ae_exists_radialPrefix_far_on_segment hr,ae_distinct_radialSpectralPoint_distances 0]
    with p hp hInj
  obtain ⟨m,hm,hFar⟩ := hp
  change (nearestTieTimes (radialSpectralPoint p) ∩ Ioo 0 r).Finite
  rw [nearestTieTimes_inter_Ioo_eq_radialPrefix (radialSpectralPoint p) m hm r hFar]
  exact (nearestTieTimes_finite_of_injective _ (hInj.comp Fin.val_injective)).inter_of_left _

theorem ae_disjoint_segmentNearestTieTimes_of_countable (r : ℝ) {D : Set ℝ} (hD : D.Countable) :
    ∀ᵐ p ∂law, Disjoint (segmentNearestTieTimes r p) D := by
  let : Countable D := hD.to_subtype
  have hAll : ∀ᵐ p ∂law, ∀ t : D, Injective (fun j ↦ dist (radialSpectralPoint p j) (t.val : ℂ)) :=
    ae_all_iff.mpr fun t ↦ ae_distinct_radialSpectralPoint_distances _
  filter_upwards [hAll] with p hp
  apply disjoint_left.mpr
  intro t ht₁ ht₂
  obtain ⟨⟨i,j,hNe,_,he⟩,_⟩ := ht₁
  exact hNe (hp ⟨t,ht₂⟩ he)

end PlanarPoissonSample

end NHBandPoisson
