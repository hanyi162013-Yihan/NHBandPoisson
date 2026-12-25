module

public import NHBandPoisson.PoissonThirdRadialNear
public import NHBandPoisson.PoissonNearestPairBisector

/-! With fewer than three atoms close to the origin's nearest radius,
all nearest atoms along a segment come from its endpoint winners. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set

namespace NHBandPoisson.PlanarPoissonSample

theorem dist_lt_on_either_side_pairBisector {r : ℝ} (hr : 0 < r) {p : ℂ × ℂ}
    (hp : p ∈ distinctNearestPairEligible 0 (r : ℂ)) (t : ℝ) :
    (dist p.1 (t : ℂ) < dist p.2 (t : ℂ) ↔ t < r*pairBisectorFraction r p) ∧
      (dist p.2 (t : ℂ) < dist p.1 (t : ℂ) ↔ r*pairBisectorFraction r p < t) := by
  let c := r*pairBisectorFraction r p
  let q (t : ℝ) := dist p.1 (t : ℂ)^2 - dist p.2 (t : ℂ)^2
  have h₀ : q 0 < 0 := sub_neg.mpr
    (pow_lt_pow_left₀ (by simpa only [Complex.ofReal_zero] using hp.1) dist_nonneg (by decide))
  have h₁ : 0 < q r := sub_pos.mpr (pow_lt_pow_left₀ hp.2 dist_nonneg (by decide))
  have heq : q c = 0 := by
    dsimp only [q, c]
    rw [dist_pairBisectorFraction_eq hr hp, sub_self]
  have hAffine (x : ℝ) : r*q x = (r-x)*q 0 + x*q r := by
    simpa only [q, Complex.ofReal_zero] using dist_sq_difference_affine_on_real_line p.1 p.2 x r
  have h := hAffine c
  rw [heq, mul_zero] at h
  have hLin : r*q t = (t-c)*(q r-q 0) := by
    linear_combination hAffine t - h
  have hPos : 0 < q r-q 0 := sub_pos.mpr (h₀.trans h₁)
  have hNeg : q t < 0 ↔ t < c := by
    calc
      q t < 0 ↔ r*q t < r*0 := (mul_lt_mul_iff_of_pos_left hr).symm
      _ ↔ (t-c)*(q r-q 0) < 0 := by rw [hLin, mul_zero]
      _ ↔ t-c < 0 := by
        have hCancel : (t-c)*(q r-q 0) < 0*(q r-q 0) ↔ t-c < 0 :=
          mul_lt_mul_iff_of_pos_right hPos
        simpa only [zero_mul] using hCancel
      _ ↔ t < c := sub_neg
  have hPos' : 0 < q t ↔ c < t := by
    rw [← mul_pos_iff_of_pos_left hr, hLin, mul_pos_iff_of_pos_right hPos, sub_pos]
  refine ⟨?_, ?_⟩
  · rw [← hNeg]
    change _ ↔ dist p.1 (t : ℂ)^2 - dist p.2 (t : ℂ)^2 < 0
    rw [sub_neg, pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg (by decide : (2 : ℕ) ≠ 0)]
  · rw [← hPos']
    change _ ↔ 0 < dist p.1 (t : ℂ)^2 - dist p.2 (t : ℂ)^2
    rw [sub_pos, pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg (by decide : (2 : ℕ) ≠ 0)]

/-- The endpoint winners are the only candidates on the segment.
Each wins on its own side of the common bisector. -/
def singleNearestSwitch (r : ℝ) (x : State) : Prop :=
  let p := nearestPairAt 0 (r : ℂ) x
  let c := r*pairBisectorFraction r p
  c ∈ Ioo 0 r ∧ dist p.1 (c : ℂ) = dist p.2 (c : ℂ) ∧
    ∀ t ∈ Icc 0 r,
      (dist p.1 (t : ℂ) < dist p.2 (t : ℂ) ↔ t < c) ∧
      (dist p.2 (t : ℂ) < dist p.1 (t : ℂ) ↔ c < t) ∧
      ∀ j : ℕ, radialSpectralPoint x j ≠ p.1 → radialSpectralPoint x j ≠ p.2 →
        min (dist p.1 (t : ℂ)) (dist p.2 (t : ℂ)) < dist (radialSpectralPoint x j) (t : ℂ)

set_option maxHeartbeats 8500000 in
theorem ae_singleNearestSwitch_of_distinct_of_not_thirdRadialNear {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂law, x ∈ distinctNearestPairEvent 0 (r : ℂ) → x ∉ thirdRadialNearEvent r →
      singleNearestSwitch r x := by
  filter_upwards [ae_radialAreaArrival_strictMono, ae_distinct_radialSpectralPoint_distances 0,
    ae_tendsto_radialSpectralPoint_dist_atTop 0, ae_distinct_radialSpectralPoint_distances (r : ℂ),
    ae_tendsto_radialSpectralPoint_dist_atTop (r : ℂ)] with x hA hI₀ hT₀ hI₁ hT₁ hDiff hThird
  let u := nearestAtomAt 0 x
  let v := nearestAtomAt (r : ℂ) x
  let S (j : ℕ) := radialSpectralPoint x j
  have hNe : u ≠ v := hDiff
  have hOrd : StrictMono (fun j ↦ ‖S j‖) := by
    intro i j hij
    have h := hA hij
    change Real.pi*‖S i‖^2 < Real.pi*‖S j‖^2 at h
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
      ((mul_lt_mul_iff_of_pos_left Real.pi_pos).mp h)
  have hU : u = S 0 := by
    by_contra h
    have hLt := dist_nearestAtomAt_lt_of_ne_radialSpectralPoint 0 x hI₀ hT₀ 0 h
    change dist u 0 < dist (S 0) 0 at hLt
    rw [dist_zero_right, dist_zero_right, show u = nearestAtomAt 0 x from rfl,
      nearestAtomAt_eq_radialSpectralPoint_label] at hLt
    exact (hOrd.monotone (Nat.zero_le _)).not_gt hLt
  have hVRange : v ∈ range S := by
    change nearestAtomAt (r : ℂ) x ∈ _
    rw [nearestAtomAt_eq_radialSpectralPoint_label]
    exact mem_range_self _
  obtain ⟨k, hk⟩ := hVRange
  have hPrev : (u,v) ∈ distinctNearestPairEligible 0 (r : ℂ) := by
    constructor
    · change dist u 0 < dist v 0
      rw [← hk]
      exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint 0 x hI₀ hT₀ k (fun h ↦ hNe (h.trans hk))
    · change dist v (r : ℂ) < dist u (r : ℂ)
      rw [hU]
      exact dist_nearestAtomAt_lt_of_ne_radialSpectralPoint (r : ℂ) x hI₁ hT₁ 0
        (fun h ↦ hNe (hU.trans h.symm))
  have hFar : ‖u‖ + 2*r < ‖S 2‖ := by
    rw [hU]
    exact lt_of_not_ge hThird
  have hNormV : ‖v‖ ≤ ‖u‖+2*r := by
    have h₁ := dist_triangle v (r : ℂ) 0
    have h₂ := dist_triangle u 0 (r : ℂ)
    rw [dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le] at h₁
    rw [dist_zero_right, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr.le] at h₂
    exact le_trans h₁ (by linarith only [h₂, hPrev.2])
  have hk₀ : k ≠ 0 := fun hz ↦ hNe (hU.trans ((congrArg S hz).symm.trans hk))
  have hk₂ : k < 2 := by
    by_contra! hn
    exact (hFar.trans_le (hOrd.monotone hn)).not_ge (hk.symm ▸ hNormV)
  have hV : v = S 1 := by
    rw [show k = 1 by omega] at hk
    exact hk.symm
  let c := r*pairBisectorFraction r (u,v)
  have hc := mem_Ioo_pairBisectorFraction hr hPrev
  have hc' : c ∈ Ioo 0 r := ⟨mul_pos hr hc.1, by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hc.2 hr⟩
  change c ∈ Ioo 0 r ∧ dist u (c : ℂ) = dist v (c : ℂ) ∧ _
  refine ⟨hc', dist_pairBisectorFraction_eq hr hPrev, ?_⟩
  intro t ht
  have hOrder := dist_lt_on_either_side_pairBisector hr hPrev t
  refine ⟨hOrder.1, hOrder.2, ?_⟩
  intro j hj₀ hj₁
  have hj : 2 ≤ j := by
    by_contra! hn
    interval_cases j
    · exact hj₀ hU.symm
    · exact hj₁ hV.symm
  have hF := hFar.trans_le (hOrd.monotone hj)
  have h₁ := dist_triangle (S j) (t : ℂ) 0
  have h₂ := dist_triangle u 0 (t : ℂ)
  rw [dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1] at h₁
  rw [dist_zero_right, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg ht.1] at h₂
  refine (min_le_left _ _).trans_lt ?_
  change dist u (t : ℂ) < dist (S j) (t : ℂ)
  linarith only [h₁,h₂,hF,ht.2]

end NHBandPoisson.PlanarPoissonSample
