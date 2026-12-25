module

public import Mathlib.Analysis.Complex.JensenFormula

/-! Express circle averages at several radii using the same finite
divisor, then compare their changes on two separated radial intervals. -/

@[expose] public section

open MeasureTheory Metric Set Real MeromorphicOn
open scoped BigOperators

namespace NHBandPoisson

theorem circleAverage_log_norm_eq_outerDivisor_sum {f : ℂ → ℂ} (hM : Meromorphic f)
    (c : ℂ) {r R : ℝ} (hr : 0<r) (hR : r≤R) :
    let D := divisor f (closedBall c R)
    let s := (D.finiteSupport (isCompact_closedBall c R)).toFinset
    circleAverage (fun z ↦ Real.log ‖f z‖) c r =
      Real.log ‖meromorphicTrailingCoeffAt f c‖+
        ∑ u ∈ s, (D u:ℝ)*(Real.log (max r ‖c-u‖)-Real.log ‖c-u‖) := by
  classical
  intro D s
  let d := divisor f (closedBall c r)
  have hd : d.support.Finite := d.finiteSupport (isCompact_closedBall c r)
  have hM₀ : MeromorphicOn f (closedBall c r) := fun z _ ↦ hM z
  have hM₁ : MeromorphicOn f (closedBall c R) := fun z _ ↦ hM z
  have hSame (u : ℂ) (hu : u∈closedBall c r) : d u=D u := by
    unfold d D
    rw [divisor_apply hM₀ hu,divisor_apply hM₁ (closedBall_subset_closedBall hR hu)]
  have hNorm (u : ℂ) : u∈closedBall c r ↔ ‖c-u‖≤r := by
    rw [mem_closedBall,dist_comm,dist_eq_norm]
  have hSupp : Function.support (fun u ↦ (d u:ℝ)*(Real.log r-Real.log ‖c-u‖))⊆↑s := by
    intro u hu
    have hN : u∈d.support := by
      by_contra hn
      exact (Function.mem_support.mp hu) (by simp [Function.notMem_support.mp hn])
    have he := hSame u (d.supportWithinDomain hN)
    apply (D.finiteSupport (isCompact_closedBall c R)).mem_toFinset.mpr
    exact Function.mem_support.mpr (he ▸ Function.mem_support.mp hN)
  have hJ := MeromorphicOn.circleAverage_log_norm (f := f) (c := c) hr.ne'
    (by simpa only [abs_of_pos hr] using hM₀)
  rw [abs_of_pos hr] at hJ
  change _ = (∑ᶠ u, (d u:ℝ)*Real.log (r*‖c-u‖⁻¹))+(d c:ℝ)*Real.log r+
    Real.log ‖meromorphicTrailingCoeffAt f c‖ at hJ
  rw [← countingFunction_finsum_eq_finsum_add hr.ne' hd,
    finsum_eq_sum_of_support_subset _ hSupp,add_comm] at hJ
  rw [hJ]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u∈closedBall c r
  · rw [hSame u hu,max_eq_left ((hNorm u).mp hu)]
  · have hD : d u=0 := by
      by_contra hne
      exact hu (d.supportWithinDomain (Function.mem_support.mpr hne))
    rw [hD,Int.cast_zero,zero_mul,max_eq_right (le_of_not_ge (mt (hNorm u).mpr hu)),sub_self,mul_zero]

private theorem log_max_difference_le {a b x : ℝ}
    (ha : 0<a) (hab : a≤b) :
    0≤Real.log (max b x)-Real.log (max a x) ∧
      Real.log (max b x)-Real.log (max a x)≤Real.log b-Real.log a := by
  have hb := ha.trans_le hab
  have hPos : 0<max a x := ha.trans_le (le_max_left _ _)
  refine ⟨sub_nonneg.mpr (Real.log_le_log hPos (max_le_max hab le_rfl)),?_⟩
  by_cases hx : x≤a
  · simp only [max_eq_left hx,max_eq_left (hx.trans hab),le_rfl]
  · have hx' : a≤x := le_of_not_ge hx
    rw [max_eq_right hx']
    by_cases hxB : x≤b
    · rw [max_eq_left hxB]
      exact sub_le_sub_left (Real.log_le_log ha hx') _
    · rw [max_eq_right (le_of_not_ge hxB),sub_self]
      exact sub_nonneg.mpr (Real.log_le_log ha hab)

set_option maxHeartbeats 1250000 in
theorem divisorAbsMass_mul_log_gap_le {f : ℂ → ℂ} (hM : Meromorphic f) (c : ℂ)
    {r a b R : ℝ} (hr : 0<r) (hra : r≤a) (hab : a≤b) (hR : b≤R) :
    let d := divisor f (closedBall c r)
    let t := (d.finiteSupport (isCompact_closedBall c r)).toFinset
    let D := divisor f (closedBall c R)
    let s := (D.finiteSupport (isCompact_closedBall c R)).toFinset
    let N := ∑ u ∈ s, max 0 (-(D u:ℝ))
    (∑ u ∈ t, |(d u:ℝ)|)*(Real.log b-Real.log a) ≤
      |circleAverage (fun z ↦ Real.log ‖f z‖) c b|+
        |circleAverage (fun z ↦ Real.log ‖f z‖) c a|+2*N*(Real.log b-Real.log a) := by
  classical
  intro d t D s N
  let L (u : ℂ) := Real.log (max b ‖c-u‖)-Real.log (max a ‖c-u‖)
  let G := Real.log b-Real.log a
  let A (v : ℝ) := circleAverage (fun z ↦ Real.log ‖f z‖) c v
  have ha : 0<a := hr.trans_le hra
  have hb : 0<b := ha.trans_le hab
  have hG : 0≤G := sub_nonneg.mpr (Real.log_le_log ha hab)
  have hD (u : ℂ) (hu : u∈closedBall c r) : d u=D u := by
    unfold d D
    rw [divisor_apply (fun z _ ↦ hM z) hu,divisor_apply (fun z _ ↦ hM z)
      (closedBall_subset_closedBall (hra.trans (hab.trans hR)) hu)]
  have hInside (u : ℂ) (hu : u∈t) : u∈closedBall c r :=
    d.supportWithinDomain ((d.finiteSupport (isCompact_closedBall c r)).mem_toFinset.mp hu)
  have hL (u : ℂ) (hu : u∈t) : L u=G := by
    have hU : ‖c-u‖≤r := by
      have h := hInside u hu
      rwa [mem_closedBall,dist_comm,dist_eq_norm] at h
    unfold L G
    rw [max_eq_left (hU.trans (hra.trans hab)),max_eq_left (hU.trans hra)]
  have ht : t⊆s := by
    intro u hu
    have hd := (d.finiteSupport (isCompact_closedBall c r)).mem_toFinset.mp hu
    exact (D.finiteSupport (isCompact_closedBall c R)).mem_toFinset.mpr
      (Function.mem_support.mpr ((hD u (hInside u hu)) ▸ Function.mem_support.mp hd))
  have hDiff : A b-A a = ∑ u ∈ s, (D u:ℝ)*L u := by
    have hAa := circleAverage_log_norm_eq_outerDivisor_sum hM c ha (hab.trans hR)
    have hAb := circleAverage_log_norm_eq_outerDivisor_sum hM c hb hR
    unfold A
    rw [hAb,hAa]
    rw [show ∀ (x y z : ℝ), (x+y)-(x+z)=y-z by intros; ring,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    unfold L
    ring
  have hEach (u : ℂ) (hu : u∈s) :
      (if u∈t then |(d u:ℝ)| *G else 0) ≤ (D u:ℝ)*L u+2*max 0 (-(D u:ℝ))*G := by
    obtain ⟨hL₀,hLG⟩ := log_max_difference_le (x := ‖c-u‖) ha hab
    change 0≤L u at hL₀
    change L u≤G at hLG
    by_cases hut : u∈t
    · rw [if_pos hut,hD u (hInside u hut),hL u hut]
      have he : |(D u:ℝ)|=(D u:ℝ)+2*max 0 (-(D u:ℝ)) := by
        by_cases h : 0≤(D u:ℝ)
        · rw [abs_of_nonneg h,max_eq_left (neg_nonpos.mpr h)]; ring
        · rw [abs_of_nonpos (le_of_not_ge h),max_eq_right (neg_nonneg.mpr (le_of_not_ge h))]; ring
      rw [he,add_mul]
    · rw [if_neg hut]
      by_cases h : 0≤(D u:ℝ)
      · exact add_nonneg (mul_nonneg h hL₀) (by positivity [le_max_left (0:ℝ) (-(D u:ℝ))])
      · rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge h))]
        have h₁ := mul_le_mul_of_nonpos_left hLG (le_of_not_ge h)
        have h₂ : 0≤-(D u:ℝ)*G := mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) hG
        nlinarith
  have hSums : (∑ u ∈ t, |(d u:ℝ)|)*G ≤ (∑ u ∈ s, (D u:ℝ)*L u)+2*N*G := by
    rw [Finset.sum_mul,show N=∑ u ∈ s, max 0 (-(D u:ℝ)) by rfl,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    have he : (∑ u ∈ t, |(d u:ℝ)| * G)=(∑ u ∈ s, if u∈t then |(d u:ℝ)| * G else 0) := by
      rw [← Finset.sum_filter]
      congr 1
      ext u
      rw [Finset.mem_filter]
      exact ⟨fun hu ↦ ⟨ht hu,hu⟩,And.right⟩
    rw [he]
    exact Finset.sum_le_sum hEach
  rw [← hDiff] at hSums
  exact hSums.trans (add_le_add ((le_abs_self (A b-A a)).trans (abs_sub _ _)) le_rfl)

end NHBandPoisson
