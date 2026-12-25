module

public import NHBandPoisson.RingNormalizedPrefixDirection

/-! Two normalized prefix sums have a covariance within an explicit
error of the normalized Brownian-bridge covariance. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 7400000 in
theorem abs_normalizedPrefixCovariance_sub_bridgeKernel
    {L : ℕ} (j k : Fin L) (hj : 0 < j.val) (hk : 0 < k.val) {q : ℝ}
    (hq : 0 ≤ q) (hBulk : q ≤ 1-(1/2:ℝ)) (v : RingIncrements L)
    (hv : ∀ y : RingIncrements L, (∑ i, v.val i*flatScoreLinear q L y.val i) = ringNormalizedPrefixEval k y) :
    |ringNormalizedPrefixEval j v-
      ((min j.val k.val : ℝ)-(j.val:ℝ)*(k.val:ℝ)/(L:ℝ))/
        (2*(1-q)/3*(Real.sqrt (j.val:ℝ)*Real.sqrt (k.val:ℝ)))| ≤
      6/(Real.sqrt (j.val:ℝ)*Real.sqrt (k.val:ℝ)) := by
  let s := prefixBonds j
  let u := centeredIndicatorDirection s
  obtain ⟨w,hw⟩ := flatScoreOnRing_surjective hq (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hBulk L u
  have hS : flatScoreLinear q L w.val = u.val := congrArg Subtype.val hw
  have hSum : (∑ i ∈ s, v.val i) = ringNormalizedPrefixEval k w := by
    rw [← dot_centeredIndicatorDirection s v, ← hS, hv]
  have hDot : (∑ i, (centeredIndicatorDirection (prefixBonds k)).val i*w.val i) =
      ∑ i ∈ prefixBonds k, w.val i := by
    simp_rw [mul_comm ((centeredIndicatorDirection (prefixBonds k)).val _)]
    exact dot_centeredIndicatorDirection _ _
  let a := 2*(1-q)/3
  let c := Real.sqrt (j.val:ℝ)*Real.sqrt (k.val:ℝ)
  have ha : 0 < a := by dsimp [a]; linarith only [hBulk]
  have hcj : 0 < Real.sqrt (j.val:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj)
  have hck : 0 < Real.sqrt (k.val:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hc : 0 < c := mul_pos hcj hck
  have hMid := abs_flatScore_inversePrefixDot_sub_bridgeKernel hq (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hBulk k j w.val hS
  change |(∑ i, (centeredIndicatorDirection (prefixBonds k)).val i*w.val i)-
    ((min k.val j.val : ℝ)-(k.val:ℝ)*(j.val:ℝ)/(L:ℝ))/a| ≤
    2*|(2*q-1)/9|/(a*(2*(1/2)/9)) at hMid
  rw [hDot,min_comm,mul_comm (k.val:ℝ) (j.val:ℝ)] at hMid
  have hBound : 2*|(2*q-1)/9|/(a*(2*(1/2)/9)) ≤ 6 := by
    apply (div_le_iff₀ (mul_pos ha (by norm_num))).mpr
    have hb : |(2*q-1)/9| ≤ 1/9 := abs_le.mpr ⟨by linarith only [hq],by linarith only [hBulk]⟩
    dsimp [a]
    linarith only [hBulk,hb]
  have hEval : ringNormalizedPrefixEval j v = (∑ i ∈ prefixBonds k, w.val i)/c := by
    rw [ringNormalizedPrefixEval_apply,show (∑ i ∈ prefixBonds j, v.val i) = _ from hSum,
      ringNormalizedPrefixEval_apply]
    dsimp [c]
    field_simp [hcj.ne',hck.ne']
  change |ringNormalizedPrefixEval j v-((min j.val k.val:ℝ)-(j.val:ℝ)*(k.val:ℝ)/(L:ℝ))/(a*c)| ≤ 6/c
  let B := (min j.val k.val:ℝ)-(j.val:ℝ)*(k.val:ℝ)/(L:ℝ)
  change |ringNormalizedPrefixEval j v-B/(a*c)| ≤ 6/c
  rw [hEval,← div_div B a c,← sub_div,abs_div,abs_of_pos hc]
  exact div_le_div_of_nonneg_right (hMid.trans hBound) hc.le

end NHBandPoisson
