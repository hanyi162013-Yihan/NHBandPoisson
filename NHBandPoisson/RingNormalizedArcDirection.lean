module

public import NHBandPoisson.RingNormalizedPrefixDirection
public import NHBandPoisson.QuadraticRingCoordinateCovarianceLimit

/-! Shifting the prefix to any starting site preserves the
inverse-Hessian direction estimates for its normalized sum. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def ringIncrementCyclicShiftCLM {L : ℕ} [NeZero L] (a : Fin L) :
    RingIncrements L →L[ℝ] RingIncrements L where
  toFun := ringIncrementCyclicShift a
  map_add' x y := Subtype.ext rfl
  map_smul' c x := Subtype.ext rfl
  cont := by
    let f (x : RingIncrements L) (i : Fin L) := x.val (i+a)
    have hVal : Continuous (Subtype.val : RingIncrements L → (Fin L → ℝ)) :=
      continuous_subtype_val
    have hf : Continuous f := continuous_pi fun i ↦ (continuous_apply (i+a)).comp hVal
    exact hf.subtype_mk (fun x ↦ (ringIncrementCyclicShift a x).property)

def ringArcBonds {L : ℕ} [NeZero L] (s j : Fin L) : Finset (Fin L) :=
  (prefixBonds j).map (Equiv.addRight s).toEmbedding

theorem card_ringArcBonds {L : ℕ} [NeZero L] (s j : Fin L) :
    (ringArcBonds s j).card = j.val := by
  rw [ringArcBonds,Finset.card_map,card_prefixBonds]

theorem mem_ringArcBonds_iff {L : ℕ} [NeZero L] (s j i : Fin L) :
    i ∈ ringArcBonds s j ↔ i-s ∈ prefixBonds j := by
  rw [ringArcBonds,Finset.mem_map]
  constructor
  · rintro ⟨a,ha,hEq⟩
    change a+s = i at hEq
    rwa [← hEq,add_sub_cancel_right]
  · intro h
    exact ⟨i-s,h,sub_add_cancel _ _⟩

def ringNormalizedArcEval {L : ℕ} [NeZero L] (s j : Fin L) : RingIncrements L →L[ℝ] ℝ :=
  (ringNormalizedPrefixEval j).comp (ringIncrementCyclicShiftCLM s)

theorem ringNormalizedArcEval_apply {L : ℕ} [NeZero L] (s j : Fin L) (y : RingIncrements L) :
    ringNormalizedArcEval s j y =
      (Real.sqrt (j.val:ℝ))⁻¹*(∑ i ∈ ringArcBonds s j, y.val i) := by
  change ringNormalizedPrefixEval j (ringIncrementCyclicShift s y) = _
  rw [ringNormalizedPrefixEval_apply,ringArcBonds,Finset.sum_map]
  rfl

theorem ringNormalizedArcEval_zero_start {L : ℕ} [NeZero L] (j : Fin L) :
    ringNormalizedArcEval 0 j = ringNormalizedPrefixEval j := by
  have hShift (y : RingIncrements L) : ringIncrementCyclicShift 0 y = y := by
    apply Subtype.ext
    funext i
    change y.val (i+0) = y.val i
    rw [add_zero]
  ext y
  change ringNormalizedPrefixEval j (ringIncrementCyclicShift 0 y) = ringNormalizedPrefixEval j y
  rw [hShift]

set_option maxHeartbeats 8300000 in
theorem exists_normalizedArcDirection
    {L : ℕ} [NeZero L] (s j : Fin L) (hj : 0 < j.val) {q : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1/2) :
    ∃ v : RingIncrements L,
      (∀ y : RingIncrements L, (∑ i, v.val i*flatScoreLinear q L y.val i) = ringNormalizedArcEval s j y) ∧
      0 < ringNormalizedArcEval s j v ∧
      (∑ i, |v.val i|) ≤ 18*Real.sqrt (j.val:ℝ) ∧ (∀ i, |v.val i| ≤ 9/Real.sqrt (j.val:ℝ)) ∧
      |ringNormalizedArcEval s j v-(1-(j.val:ℝ)/(L:ℝ))/(2*(1-q)/3)| ≤ 6/(j.val:ℝ) := by
  obtain ⟨v,hRep,hV,hNorm,hSup,hApprox⟩ := exists_normalizedPrefixDirection j hj hq hBulk
  let u := ringIncrementCyclicShift (-s) v
  have hU (i : Fin L) : u.val i = v.val (i+(-s)) := rfl
  have hInv : ringIncrementCyclicShift s u = v := by
    apply Subtype.ext
    funext i
    change v.val ((i+s)+(-s)) = v.val i
    rw [add_neg_cancel_right]
  have hVar : ringNormalizedArcEval s j u = ringNormalizedPrefixEval j v := by
    change ringNormalizedPrefixEval j (ringIncrementCyclicShift s u) = _
    rw [hInv]
  refine ⟨u,?_,hVar ▸ hV,?_,?_,?_⟩
  · intro y
    let y₀ := ringIncrementCyclicShift s y
    have hShift (i : Fin L) :
        u.val i*flatScoreLinear q L y.val i = v.val (i+(-s))*flatScoreLinear q L y₀.val (i+(-s)) := by
      change _ = v.val (i+(-s))*flatScoreLinear q L (fun a ↦ y.val (a+s)) (i+(-s))
      rw [hU,flatScoreLinear_cyclicShift,neg_add_cancel_right]
    simp_rw [hShift]
    have hSum : (∑ i, v.val (i+(-s))*flatScoreLinear q L y₀.val (i+(-s))) =
        ∑ i, v.val i*flatScoreLinear q L y₀.val i :=
      Equiv.sum_comp (Equiv.addRight (-s)) (fun i ↦ v.val i*flatScoreLinear q L y₀.val i)
    rw [hSum,hRep y₀]
    rfl
  · have hSum : (∑ i, |u.val i|) = ∑ i, |v.val i| :=
      Equiv.sum_comp (Equiv.addRight (-s)) (fun i ↦ |v.val i|)
    rwa [hSum]
  · exact fun i ↦ hSup (i+(-s))
  · rwa [hVar]

end NHBandPoisson
