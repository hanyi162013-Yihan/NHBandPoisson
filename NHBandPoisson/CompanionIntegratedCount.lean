module

public import NHBandPoisson.CompanionCircleAverage
public import NHBandPoisson.CompanionPoleMultiplicity

/-! Jensen's companion count after integration over the marked point. -/

@[expose] public section

open Filter MeasureTheory Metric Set MeromorphicOn
open scoped ENNReal BigOperators Classical

namespace NHBandPoisson

set_option maxHeartbeats 1000000 in
theorem companionCount_le_circleAverage_add_poleWeights
    {f : ℂ → ℂ} (hM : Meromorphic f) (p : Finset ℂ)
    (hPoles : ∀ w : ℂ, (((if w∈p then (-1:ℤ) else 0):ℤ):WithTop ℤ)≤meromorphicOrderAt f w)
    {x : ℂ} (hx : AnalyticAt ℂ f x) (hd : deriv f x≠0) {r : ℝ} (hr : 0<r)
    {n : ℕ} (hn : n≤{w : ℂ | w∈closedBall x (2*r) ∧ w≠x ∧ AnalyticAt ℂ f w ∧ f w=f x}.ncard) :
    (n:ℝ≥0∞)*ENNReal.ofReal (Real.log 2) ≤
      ENNReal.ofReal (Real.circleAverage
        (fun w ↦ Real.log ‖normalizedMeromorphicCompanion f x w‖) x (4*r))+
      ∑ w ∈ p, ENNReal.ofReal (Real.log ((4*r)*‖x-w‖⁻¹)) := by
  classical
  let q := normalizedMeromorphicCompanion f x
  let D := divisor q (closedBall x (4*r))
  let L (w : ℂ) := Real.log ((4*r)*‖x-w‖⁻¹)
  let C := Real.circleAverage (fun w ↦ Real.log ‖q w‖) x (4*r)
  let g (w : ℂ) := max 0 (-(D w:ℝ))*L w
  have hD (w : ℂ) : max 0 (-(D w:ℝ))≤(if w∈p then 1 else 0) :=
    normalizedCompanion_neg_divisor_le_of_simplePoles hM p hPoles hx hd (4*r) w
  have hSupp : Function.support g⊆↑p := by
    intro w hw
    by_contra hwp
    have hZ := le_antisymm ((hD w).trans_eq (if_neg hwp)) (le_max_left ..)
    exact (Function.mem_support.mp hw) (by simp [g,hZ])
  have hL : ∑ᶠ w, g w≤∑ w ∈ p, max (L w) 0 := by
    rw [finsum_eq_sum_of_support_subset _ hSupp]
    apply Finset.sum_le_sum
    intro w hw
    calc
      _ ≤ max 0 (-(D w:ℝ))*max (L w) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (le_max_left _ _)
      _ ≤ 1*max (L w) 0 :=
        mul_le_mul_of_nonneg_right (by simpa only [if_pos hw] using hD w) (le_max_right _ _)
      _ = _ := one_mul _
  have hJ := (regularPreimages_mul_log_two_le hM hx hd hr).2
  have hlog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hN : (n:ℝ)*Real.log 2≤C+∑ w ∈ p, max (L w) 0 := by
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hlog).trans (hJ.trans ?_)
    exact add_le_add le_rfl hL
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal hN).trans (ENNReal.ofReal_add_le.trans_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_right _ _)]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : 0≤L w
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h),ENNReal.ofReal_zero,ENNReal.ofReal_of_nonpos (le_of_not_ge h)]

set_option maxHeartbeats 1400000 in
theorem lintegral_companionCount_mul_log_two_le {f : ℂ → ℂ}
    (hf : Measurable f) (hM : Meromorphic f) (p : Finset ℂ)
    (hPoles : ∀ w : ℂ, (((if w∈p then (-1:ℤ) else 0):ℤ):WithTop ℤ)≤meromorphicOrderAt f w)
    (s : Set ℂ) (hs : s.Finite) (c : ℂ) {R T r : ℝ} (hr : 0<r) (hRT : R+4*r≤T)
    (hGood : ∀ z∈ball c T, z∉s → AnalyticAt ℂ f z ∧ deriv f z≠0)
    (n : ℂ → ℕ) (hn : Measurable n)
    (hN : ∀ x∈ball c R, x∉s →
      n x≤{w : ℂ | w∈closedBall x (2*r) ∧ w≠x ∧ AnalyticAt ℂ f w ∧ f w=f x}.ncard) :
    (∫⁻ x in ball c R, (n x:ℝ≥0∞))*ENNReal.ofReal (Real.log 2) ≤
      ENNReal.ofReal (4*r)*(∫⁻ z in ball c T, logarithmicDerivativeSize f z)+
      ((p.filter (fun w ↦ w∈closedBall c T)).card:ℝ≥0∞)*ENNReal.ofReal (2*Real.pi*(4*r)^2) := by
  let μ := (volume : Measure ℂ).restrict (ball c R)
  let H (x : ℂ) :=
    ENNReal.ofReal (Real.circleAverage (fun w ↦ Real.log ‖normalizedMeromorphicCompanion f x w‖) x (4*r))
  let P (w x : ℂ) := ENNReal.ofReal (Real.log ((4*r)*‖x-w‖⁻¹))
  let G (x : ℂ) := ∑ w ∈ p, P w x
  have hP (w : ℂ) : Measurable (P w) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
      (((continuous_id.sub continuous_const).norm.measurable.inv).const_mul (4*r)))
  have hG : Measurable G := Finset.measurable_fun_sum _ fun w _ ↦ hP w
  have hS : ∀ᵐ x : ℂ ∂volume, x∉s := by
    rw [ae_iff]
    push Not
    exact hs.measure_zero volume
  have hPoint : ∀ᵐ x ∂μ, (n x:ℝ≥0∞)*ENNReal.ofReal (Real.log 2)≤H x+G x := by
    filter_upwards [ae_restrict_of_ae hS,ae_restrict_mem measurableSet_ball] with x hxS hxR
    have hxT : x∈ball c T := ball_subset_ball (by linarith) hxR
    exact companionCount_le_circleAverage_add_poleWeights hM p hPoles
      (hGood x hxT hxS).1 (hGood x hxT hxS).2 hr (hN x hxR hxS)
  have hCast : Measurable (fun x ↦ (n x:ℝ≥0∞)) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k:ℝ≥0∞))).comp hn
  change (∫⁻ x, (n x:ℝ≥0∞) ∂μ)*_≤_
  rw [← lintegral_mul_const _ hCast]
  refine (lintegral_mono_ae hPoint).trans ?_
  rw [lintegral_add_right H hG]
  apply add_le_add
  · exact lintegral_circleAverage_companionLog_le hf hM s hs c (by positivity) hRT hGood
  · change (∫⁻ x, ∑ w ∈ p, P w x ∂μ)≤_
    rw [lintegral_finsetSum _ (fun w _ ↦ hP w)]
    calc
      _ ≤ ∑ w ∈ p, if w∈closedBall c T then ENNReal.ofReal (2*Real.pi*(4*r)^2) else 0 := by
        apply Finset.sum_le_sum
        intro w _
        by_cases hw : w∈closedBall c T
        · rw [if_pos hw]
          exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
            (lintegral_log_pole_le w (show 0<4*r by positivity))
        · rw [if_neg hw]
          have hZero : ∀ᵐ x ∂μ, P w x=0 := by
            filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
            have hDist : 4*r≤‖x-w‖ := by
              have hw' : T<dist w c := lt_of_not_ge (fun h ↦ hw (mem_closedBall.mpr h))
              have hTr := dist_triangle w x c
              rw [dist_comm w x,dist_eq_norm x w] at hTr
              exact le_of_lt (by linarith [mem_ball.mp hx])
            have hNZ : 0<‖x-w‖ := (show 0<4*r by positivity).trans_le hDist
            unfold P
            apply ENNReal.ofReal_of_nonpos
            rw [← div_eq_mul_inv]
            exact Real.log_nonpos (by positivity) (div_le_one_of_le₀ hDist hNZ.le)
          rw [lintegral_congr_ae hZero,lintegral_zero]
      _ = _ := by rw [← Finset.sum_filter]; simp [nsmul_eq_mul]

end NHBandPoisson
