module

public import NHBandPoisson.RingNormalizedArcDirection
public import NHBandPoisson.RingNormalizedPrefixCovariance

/-! The covariance of two normalized arc sums is approximated by
their weighted overlap, with the finite-ring centering correction. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem centeredIndicatorDirection_ringArcBonds_apply {L : ℕ} [NeZero L] (s j i : Fin L) :
    (centeredIndicatorDirection (ringArcBonds s j)).val i =
      (centeredIndicatorDirection (prefixBonds j)).val (i-s) := by
  rw [centeredIndicatorDirection_apply,centeredIndicatorDirection_apply,card_ringArcBonds,
    card_prefixBonds]
  simp only [mem_ringArcBonds_iff]

theorem sum_sq_ringBackwardDifference_centeredArc_le {L : ℕ} [NeZero L] (s j : Fin L) :
    (∑ i, ringBackwardDifference (centeredIndicatorDirection (ringArcBonds s j)).val i^2) ≤ 2 := by
  let f := (centeredIndicatorDirection (prefixBonds j)).val
  have h (i : Fin L) :
      ringBackwardDifference (centeredIndicatorDirection (ringArcBonds s j)).val i =
        ringBackwardDifference f (i-s) := by
    unfold ringBackwardDifference
    rw [centeredIndicatorDirection_ringArcBonds_apply,centeredIndicatorDirection_ringArcBonds_apply]
    change f (i-s)-f ((finRotate L).symm i-s) = _
    simp only [finRotate_symm_apply,sub_right_comm i (1:Fin L) s]
  simp_rw [h,sub_eq_add_neg]
  have hSum : (∑ i, ringBackwardDifference f (i+(-s))^2) = ∑ i, ringBackwardDifference f i^2 :=
    Equiv.sum_comp (Equiv.addRight (-s)) (fun i ↦ ringBackwardDifference f i^2)
  rw [hSum]
  exact sum_sq_ringBackwardDifference_centeredPrefix_le j

theorem abs_flatScore_inverseArcDot_sub_bridgeKernel {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) {L : ℕ} [NeZero L] (s j t k : Fin L)
    (v : Fin L → ℝ) (hv : flatScoreLinear q L v = (centeredIndicatorDirection (ringArcBonds t k)).val) :
    let a := 2*(1-q)/3
    let b := (2*q-1)/9
    |(∑ i, (centeredIndicatorDirection (ringArcBonds s j)).val i*v i)-
      (((ringArcBonds s j ∩ ringArcBonds t k).card:ℝ)-(j.val:ℝ)*(k.val:ℝ)/(L:ℝ))/a| ≤
      2*|b|/(a*(2*δ/9)) := by
  intro a b
  let u := (centeredIndicatorDirection (ringArcBonds s j)).val
  let d := Real.sqrt 2
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd₂ : d^2 = 2 := Real.sq_sqrt (by norm_num)
  have hU : (∑ i, ringBackwardDifference u i^2) ≤ d^2 :=
    hd₂.symm ▸ sum_sq_ringBackwardDifference_centeredArc_le s j
  have hV : (∑ i, ringBackwardDifference (flatScoreLinear q L v) i^2) ≤ d^2 := by
    rw [hv,hd₂]
    exact sum_sq_ringBackwardDifference_centeredArc_le t k
  have h := abs_flatScore_inverseDot_sub_scalarDot hq hδ hδ' hBulk hd hd u v hU hV
  change |(∑ i, u i*v i)-(∑ i, u i*flatScoreLinear q L v i)/a| ≤
    |b| * (d*d)/(a*(2*δ/9)) at h
  rw [hv,dot_centeredIndicatorDirections,card_ringArcBonds,card_ringArcBonds,← sq,hd₂,mul_comm |b|] at h
  exact h

set_option maxHeartbeats 8200000 in
theorem abs_normalizedArcCovariance_sub_bridgeKernel
    {L : ℕ} [NeZero L] (s j t k : Fin L) (hj : 0 < j.val) (hk : 0 < k.val) {q : ℝ}
    (hq : 0 ≤ q) (hBulk : q ≤ 1-(1/2:ℝ)) (v : RingIncrements L)
    (hv : ∀ y : RingIncrements L, (∑ i, v.val i*flatScoreLinear q L y.val i) = ringNormalizedArcEval t k y) :
    |ringNormalizedArcEval s j v-
      (((ringArcBonds s j ∩ ringArcBonds t k).card:ℝ)-(j.val:ℝ)*(k.val:ℝ)/(L:ℝ))/
        (2*(1-q)/3*(Real.sqrt (j.val:ℝ)*Real.sqrt (k.val:ℝ)))| ≤
      6/(Real.sqrt (j.val:ℝ)*Real.sqrt (k.val:ℝ)) := by
  let A := ringArcBonds s j
  let B := ringArcBonds t k
  let u := centeredIndicatorDirection A
  obtain ⟨w,hw⟩ := flatScoreOnRing_surjective hq (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hBulk L u
  have hS : flatScoreLinear q L w.val = u.val := congrArg Subtype.val hw
  have hSum : (∑ i ∈ A, v.val i) = ringNormalizedArcEval t k w := by
    rw [← dot_centeredIndicatorDirection A v,← hS,hv]
  have hDot : (∑ i, (centeredIndicatorDirection B).val i*w.val i) = ∑ i ∈ B, w.val i := by
    simp_rw [mul_comm ((centeredIndicatorDirection B).val _)]
    exact dot_centeredIndicatorDirection _ _
  let a := 2*(1-q)/3
  let c := Real.sqrt (j.val:ℝ)*Real.sqrt (k.val:ℝ)
  have ha : 0 < a := by dsimp [a]; linarith only [hBulk]
  have hcj : 0 < Real.sqrt (j.val:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj)
  have hck : 0 < Real.sqrt (k.val:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hc : 0 < c := mul_pos hcj hck
  have hMid := abs_flatScore_inverseArcDot_sub_bridgeKernel hq (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hBulk t k s j w.val hS
  change |(∑ i, (centeredIndicatorDirection B).val i*w.val i)-
    (((B ∩ A).card:ℝ)-(k.val:ℝ)*(j.val:ℝ)/(L:ℝ))/a| ≤
    2*|(2*q-1)/9|/(a*(2*(1/2)/9)) at hMid
  rw [hDot,Finset.inter_comm B A,mul_comm (k.val:ℝ) (j.val:ℝ)] at hMid
  have hBound : 2*|(2*q-1)/9|/(a*(2*(1/2)/9)) ≤ 6 := by
    apply (div_le_iff₀ (mul_pos ha (by norm_num))).mpr
    have hb : |(2*q-1)/9| ≤ 1/9 := abs_le.mpr ⟨by linarith only [hq],by linarith only [hBulk]⟩
    dsimp [a]
    linarith only [hBulk,hb]
  have hEval : ringNormalizedArcEval s j v = (∑ i ∈ B, w.val i)/c := by
    rw [ringNormalizedArcEval_apply,show (∑ i ∈ ringArcBonds s j, v.val i) = _ from hSum,
      ringNormalizedArcEval_apply]
    dsimp [c]
    field_simp [hcj.ne',hck.ne']
    rfl
  let K := ((A ∩ B).card:ℝ)-(j.val:ℝ)*(k.val:ℝ)/(L:ℝ)
  change |ringNormalizedArcEval s j v-K/(a*c)| ≤ 6/c
  rw [hEval,← div_div K a c,← sub_div,abs_div,abs_of_pos hc]
  exact div_le_div_of_nonneg_right (hMid.trans hBound) hc.le

end NHBandPoisson
