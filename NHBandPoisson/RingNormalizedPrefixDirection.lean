module

public import NHBandPoisson.RingCoordinateHaarSplit
public import NHBandPoisson.RingFlatScoreBounds
public import NHBandPoisson.FlatScoreInverseCoordinate
public import NHBandPoisson.FlatScoreInversePrefix

/-! The inverse-Hessian direction for a normalized prefix sum has
bounded variance and supremum norm, and its absolute coordinate sum
grows at most as the square root of the prefix length. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def ringCoordinateContinuousEval {L : ℕ} (i : Fin L) : RingIncrements L →L[ℝ] ℝ :=
  { ringCoordinateEval i with
    cont := (continuous_apply i).comp continuous_subtype_val }

def ringNormalizedPrefixEval {L : ℕ} (j : Fin L) : RingIncrements L →L[ℝ] ℝ :=
  (Real.sqrt (j.val:ℝ))⁻¹ • ∑ i ∈ prefixBonds j, ringCoordinateContinuousEval i

theorem ringNormalizedPrefixEval_apply {L : ℕ} (j : Fin L) (y : RingIncrements L) :
    ringNormalizedPrefixEval j y = (Real.sqrt (j.val:ℝ))⁻¹*(∑ i ∈ prefixBonds j, y.val i) := by
  simp only [ringNormalizedPrefixEval,smul_apply,smul_eq_mul,sum_apply]
  rfl

theorem sum_abs_centeredIndicatorDirection_le {L : ℕ} (hL : 0 < L) (s : Finset (Fin L)) :
    (∑ i, |(centeredIndicatorDirection s).val i|) ≤ 2*(s.card:ℝ) := by
  let e (i : Fin L) : ℝ := if i ∈ s then 1 else 0
  let c : ℝ := (s.card:ℝ)/(L:ℝ)
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have he (i : Fin L) : 0 ≤ e i := by dsimp [e]; split_ifs <;> norm_num
  have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hL'.le
  have h (i : Fin L) : |(centeredIndicatorDirection s).val i| ≤ e i+c := by
    rw [centeredIndicatorDirection_apply]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (he i),abs_of_nonneg hc])
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_
  simp only [e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hE : (∑ i : Fin L, if i ∈ s then (1:ℝ) else 0) = (s.card:ℝ) := by
    rw [← Finset.sum_filter]
    have h' : Finset.univ.filter (fun i : Fin L ↦ i ∈ s) = s := by ext i; simp
    rw [h']
    simp
  rw [hE,show (L:ℝ)*c = s.card by dsimp [c]; field_simp [hL'.ne']]
  ring

set_option maxHeartbeats 10500000 in
theorem exists_normalizedPrefixDirection
    {L : ℕ} (j : Fin L) (hj : 0 < j.val) {q : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1/2) :
    ∃ v : RingIncrements L,
      (∀ y : RingIncrements L, (∑ i, v.val i*flatScoreLinear q L y.val i) = ringNormalizedPrefixEval j y) ∧
      0 < ringNormalizedPrefixEval j v ∧
      (∑ i, |v.val i|) ≤ 18*Real.sqrt (j.val:ℝ) ∧ (∀ i, |v.val i| ≤ 9/Real.sqrt (j.val:ℝ)) ∧
      |ringNormalizedPrefixEval j v-(1-(j.val:ℝ)/(L:ℝ))/(2*(1-q)/3)| ≤ 6/(j.val:ℝ) := by
  let δ : ℝ := 1/2
  have hδ : 0 < δ := by norm_num [δ]
  have hδ' : δ ≤ 1 := by norm_num [δ]
  have hBulk' : q ≤ 1-δ := by dsimp [δ]; linarith only [hBulk]
  let s := prefixBonds j
  let u := centeredIndicatorDirection s
  obtain ⟨w,hW⟩ := flatScoreOnRing_surjective hq hδ hδ' hBulk' L u
  have hScore : flatScoreLinear q L w.val = u.val := congrArg Subtype.val hW
  have hRep (y : RingIncrements L) : (∑ i, w.val i*flatScoreLinear q L y.val i) = ∑ i ∈ s, y.val i := by
    rw [flatScoreLinear_symmetric,hScore,dot_centeredIndicatorDirection]
  let c := Real.sqrt (j.val:ℝ)
  have hjR : 0 < (j.val:ℝ) := Nat.cast_pos.mpr hj
  have hc : 0 < c := Real.sqrt_pos.mpr hjR
  have hc₂ : c^2 = (j.val:ℝ) := Real.sq_sqrt hjR.le
  let v : RingIncrements L := c⁻¹ • w
  have hv (i : Fin L) : v.val i = c⁻¹*w.val i := rfl
  have hRep' (y : RingIncrements L) :
      (∑ i, v.val i*flatScoreLinear q L y.val i) = ringNormalizedPrefixEval j y := by
    simp_rw [hv,mul_assoc,← Finset.mul_sum,hRep,ringNormalizedPrefixEval_apply]
    rfl
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr j.pos
  have hShort : (j.val:ℝ)/(L:ℝ) < 1 := (div_lt_one hL').mpr (Nat.cast_lt.mpr j.isLt)
  have hw₀ : w ≠ 0 := by
    intro hw
    let i : Fin L := ⟨0,j.pos⟩
    have hi : i ∈ s := by
      simpa only [s,prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def] using hj
    have h := congrFun hScore i
    rw [show u.val i = _ from centeredIndicatorDirection_apply s i,ite_eq_left hi,
      show s.card = j.val from card_prefixBonds j] at h
    rw [hw] at h
    simp only [Submodule.coe_zero,map_zero,Pi.zero_apply] at h
    linarith only [h,hShort]
  have hv₀ : v ≠ 0 := smul_ne_zero (inv_ne_zero hc.ne') hw₀
  have hSq : 0 < ∑ i, v.val i^2 := by
    by_contra! h
    apply hv₀
    apply Subtype.ext
    funext i
    have hi := (Finset.single_le_sum (f := fun p ↦ v.val p^2)
      (fun p _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans h
    change v.val i = 0
    nlinarith only [hi]
  have hVar : 0 < ringNormalizedPrefixEval j v := by
    rw [← hRep' v]
    exact (mul_pos (by positivity : 0 < 2*δ/9) hSq).trans_le
      (flatScoreLinear_coercive hq hδ.le hδ' hBulk' v.val)
  have hOne : (∑ i, |w.val i|) ≤ 18*(j.val:ℝ) := by
    have h := (mul_sum_abs_le_sum_abs_flatScoreLinear hq hδ.le hδ' hBulk' w.val)
    rw [hScore] at h
    have hB := h.trans (sum_abs_centeredIndicatorDirection_le j.pos s)
    change (2*δ/9)*(∑ i, |w.val i|) ≤ 2*(s.card:ℝ) at hB
    rw [show s.card = j.val from card_prefixBonds j] at hB
    norm_num [δ] at hB
    linarith only [hB]
  have hSup (i : Fin L) : |w.val i| ≤ 9 := by
    have h := abs_le_of_flatScoreLinear_bound hq hδ hδ' hBulk' j.pos w.val (M := 1) (fun k ↦ by
      rw [hScore,show u.val k = _ from centeredIndicatorDirection_apply s k]
      have h₀ : 0 ≤ (s.card:ℝ)/(L:ℝ) := div_nonneg (Nat.cast_nonneg _) hL'.le
      have h₁ : (s.card:ℝ)/(L:ℝ) ≤ 1 := by
        rw [show s.card = j.val from card_prefixBonds j]
        exact hShort.le
      split_ifs <;> exact abs_le.mpr ⟨by linarith only [h₀,h₁],by linarith only [h₀,h₁]⟩) i
    norm_num [δ] at h
    exact h
  refine ⟨v,hRep',hVar,?_,?_,?_⟩
  · simp_rw [hv,abs_mul,abs_of_pos (inv_pos.mpr hc),← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hOne (inv_nonneg.mpr hc.le)).trans_eq ?_
    change c⁻¹*(18*(j.val:ℝ)) = 18*c
    rw [← hc₂]
    field_simp [hc.ne']
  · intro i
    rw [hv,abs_mul,abs_of_pos (inv_pos.mpr hc)]
    exact (mul_le_mul_of_nonneg_left (hSup i) (inv_nonneg.mpr hc.le)).trans_eq (by rw [div_eq_inv_mul])
  · let a := 2*(1-q)/3
    have ha : 0 < a := by dsimp [a]; linarith only [hBulk]
    have hMid := abs_flatScore_inversePrefixDot_sub_bridgeKernel hq hδ hδ' hBulk' j j w.val hScore
    have hDot : (∑ i, u.val i*w.val i) = ∑ i ∈ s, w.val i := by
      simp_rw [mul_comm (u.val _)]
      exact dot_centeredIndicatorDirection s w
    change |(∑ i, u.val i*w.val i)-((min j.val j.val:ℝ)-(j.val:ℝ)*(j.val:ℝ)/(L:ℝ))/a| ≤
      2*|(2*q-1)/9|/(a*(2*δ/9)) at hMid
    rw [hDot,min_self] at hMid
    have hBound : 2*|(2*q-1)/9|/(a*(2*δ/9)) ≤ 6 := by
      apply (div_le_iff₀ (mul_pos ha (by positivity))).mpr
      have hb : |(2*q-1)/9| ≤ 1/9 := abs_le.mpr ⟨by linarith only [hq],by linarith only [hBulk]⟩
      dsimp [a,δ]
      linarith only [hBulk,hb]
    have hs : ringNormalizedPrefixEval j v = (∑ i ∈ s, w.val i)/(j.val:ℝ) := by
      rw [ringNormalizedPrefixEval_apply]
      simp_rw [hv,← Finset.mul_sum]
      change c⁻¹*(c⁻¹*(∑ i ∈ s, w.val i)) = _
      rw [← hc₂]
      field_simp [hc.ne']
    rw [hs,show (1-(j.val:ℝ)/(L:ℝ))/a =
        (((j.val:ℝ)-(j.val:ℝ)*(j.val:ℝ)/(L:ℝ))/a)/(j.val:ℝ) by field_simp [hjR.ne',ha.ne'],
      ← sub_div,abs_div,abs_of_pos hjR]
    exact div_le_div_of_nonneg_right (hMid.trans hBound) hjR.le

end NHBandPoisson
