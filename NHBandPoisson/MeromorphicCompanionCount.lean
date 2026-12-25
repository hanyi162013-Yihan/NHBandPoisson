module

public import Mathlib.Analysis.Complex.JensenFormula

/-! Apply Jensen's formula to a normalized meromorphic function.
Zeros in the inner disk each contribute at least log two. -/

@[expose] public section

open Complex Metric Real MeromorphicOn MeromorphicAt
open scoped BigOperators Classical

namespace NHBandPoisson

set_option maxHeartbeats 850000 in
theorem meromorphic_innerZeros_mul_log_two_le {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hf : MeromorphicOn f (closedBall c (4*r))) (hc : AnalyticAt ℂ f c) (hOne : f c=1)
    (t : Finset ℂ) (ht : (divisor f (closedBall c (4*r))).support=t) :
    (∑ u ∈ t, if u∈closedBall c (2*r) then max 0 ((divisor f (closedBall c (4*r)) u):ℝ) else 0)*
      Real.log 2≤circleAverage (fun w ↦ Real.log ‖f w‖) c (4*r)+
        ∑ u ∈ t, max 0 (-((divisor f (closedBall c (4*r)) u):ℝ))*Real.log ((4*r)*‖c-u‖⁻¹) := by
  let D := divisor f (closedBall c (4*r))
  let L (u : ℂ) := Real.log ((4*r)*‖c-u‖⁻¹)
  have hr₄ : 0<4*r := by positivity
  have hc' : c∈closedBall c (4*r) := mem_closedBall_self hr₄.le
  have hNZ : f c≠0 := by simp [hOne]
  have hD₀ : D c=0 := by
    unfold D
    rw [MeromorphicOn.divisor_apply hf hc',hc.meromorphicOrderAt_eq,hc.analyticOrderAt_eq_zero.mpr hNZ]
    rfl
  have hJ := MeromorphicOn.circleAverage_log_norm (f := f) (c := c) (ne_of_gt hr₄) (by rwa [abs_of_pos hr₄])
  have hJ₀ : circleAverage (fun w ↦ Real.log ‖f w‖) c (4*r)=∑ᶠ u, (D u:ℝ)*L u := by
    rw [abs_of_pos hr₄] at hJ
    change _=(∑ᶠ u, (D u:ℝ)*L u)+(D c:ℝ)*Real.log (4*r)+
      Real.log ‖meromorphicTrailingCoeffAt f c‖ at hJ
    rw [hD₀,hc.meromorphicTrailingCoeffAt_of_ne_zero hNZ,hOne,norm_one,Real.log_one] at hJ
    simpa only [Int.cast_zero,zero_mul,add_zero] using hJ
  have hSupp : Function.support (fun u : ℂ ↦ (D u:ℝ)*L u)⊆↑t := by
    intro u hu
    rw [← ht]
    apply Function.mem_support.mpr
    intro h
    exact (Function.mem_support.mp hu) (by rw [h,Int.cast_zero,zero_mul])
  have hJ₁ : circleAverage (fun w ↦ Real.log ‖f w‖) c (4*r)=∑ u ∈ t, (D u:ℝ)*L u :=
    hJ₀.trans (finsum_eq_sum_of_support_subset _ hSupp)
  change (∑ u ∈ t, if u∈closedBall c (2*r) then max 0 (D u:ℝ) else 0)*Real.log 2≤
    circleAverage (fun w ↦ Real.log ‖f w‖) c (4*r)+∑ u ∈ t, max 0 (-(D u:ℝ))*L u
  rw [hJ₁,← Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u hu
  have huS : u∈D.support := by rw [ht]; exact hu
  have huc : c≠u := by
    intro he
    subst u
    exact (Function.mem_support.mp huS) hD₀
  have hU := D.supportWithinDomain huS
  have hDist : ‖c-u‖≤4*r := by
    have hUD : dist u c≤4*r := hU
    simpa only [dist_comm u c,dist_eq_norm] using hUD
  have hNorm : 0<‖c-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc)
  have hL₀ : 0≤L u := by
    unfold L
    rw [← div_eq_mul_inv]
    exact Real.log_nonneg ((one_le_div hNorm).mpr hDist)
  have hP : (D u:ℝ)+max 0 (-(D u:ℝ))=max 0 (D u:ℝ) := by
    obtain h | h := le_total (D u:ℝ) 0
    · rw [max_eq_right (neg_nonneg.mpr h),max_eq_left h]
      ring
    · rw [max_eq_left (neg_nonpos.mpr h),max_eq_right h]
      ring
  rw [← add_mul,hP]
  by_cases hu' : u∈closedBall c (2*r)
  · rw [ite_eq_left hu']
    have hd : ‖c-u‖≤2*r := by
      have hD : dist u c≤2*r := hu'
      simpa only [dist_comm u c,dist_eq_norm] using hD
    apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
    unfold L
    rw [← div_eq_mul_inv]
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ hNorm).mpr (by linarith))
  · rw [ite_eq_right hu',zero_mul]
    exact mul_nonneg (le_max_left _ _) hL₀

end NHBandPoisson
