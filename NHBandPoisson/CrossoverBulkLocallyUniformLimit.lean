module

public import NHBandPoisson.CrossoverBulkMovingDividedLimit
public import NHBandPoisson.CrossoverBulkFiniteFactorialDensity
public import NHBandPoisson.CrossoverBulkMovingOffsetRecentering
public import NHBandPoisson.CrossoverMovingOffsetConvergence

/-! The moving-offset divided limit has a common multiplier at all
microscopic configurations, including those with nonzero mean. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ComplexOrder ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)

set_option maxHeartbeats 6200000 in
theorem exists_tendsto_crossoverBulkFiniteDivided_trace_zero_movingOffsets
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let τ₀ := crossoverEffectiveRatio τ a₀
    let hτ₀ : 0<τ₀ := div_pos hτ (by linarith only [hδ,hA])
    ∃ θ : ℝ,∀ (d : ℕ→F→ℂ) (d₀ : F→ℂ),Tendsto d atTop (𝓝 d₀) →
      (∀ n,(diagonal (d n)).trace=0) → (diagonal d₀).trace=0 →
      Tendsto (fun n ↦ crossoverBulkFiniteDividedDensity (1+L n) (r n) (k+1) (a n) (d n))
        atTop (𝓝 (θ*(crossoverCenterCanonicalLimit k hτ₀ d₀).re)) := by
  intro τ₀ hτ₀
  obtain ⟨v,_,hT⟩ := exists_tendsto_crossoverBulkDivided_canonical_common_factor_movingOffsets
    hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRank hRatio
  let l n := 1+L n
  let W n := r n+1
  let p n := W n-(k+1)
  let N n := k+1+p n
  have hN n : N n=1+r n := by unfold N p W; have := hRank n; omega
  have hWidth n : k+1≤N n := Nat.le_add_right _ _
  let m n := (l n+1)*N n-(k+1)
  let e n := schurFlagRingLayout (ringGinibreSchurSizeEq (W:=N n) (L:=l n+1) (by have := hWidth n; omega) (by omega))
    (ringGinibreSchurComplementSizeEq (by have := hWidth n; omega) (by omega) (hWidth n))
  let i₀ n := schurFlagRingPivots (e n) (hWidth n)
  obtain ⟨L₀,hL₀,hRatio₀⟩ := crossoverCenterCanonicalLimit_aspectSchedule k hτ₀
  have hReal := (crossoverCenterCanonicalLimit_convergence k L₀ id hL₀ tendsto_id hτ₀ hRatio₀).2.1
  refine ⟨v.re,fun d d₀ hd hDt hD₀ ↦ ?_⟩
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto d hd).exists_norm_le
  let B := max C 0
  have hB : 0≤B := le_max_right _ _
  have hBound n : ‖d n‖≤B := (hC _ (mem_range_self _)).trans (le_max_left _ _)
  have hLimit := (Complex.continuous_re.tendsto _).comp
    (hT d d₀ hd hDt hD₀ hB hBound m e i₀)
  have hV : (v*crossoverCenterCanonicalLimit k hτ₀ d₀).re =
      v.re*(crossoverCenterCanonicalLimit k hτ₀ d₀).re := by rw [← hReal d₀]; simp [Complex.mul_re]
  rw [hV] at hLimit
  refine hLimit.congr fun n ↦ ?_
  have hCal (W' : ℕ) (hW' : W'=1+r n) (hW : k+1≤W') :
      let layout := schurFlagRingLayout
        (ringGinibreSchurSizeEq (W:=W') (L:=l n+1) (by omega) (by omega))
        (ringGinibreSchurComplementSizeEq (by omega) (by omega) hW)
      let pivots := schurFlagRingPivots layout hW
      crossoverBulkFiniteDividedDensity (l n) (r n) (k+1) (a n) (d n) =
        (schurFlagFiniteDividedDensity layout pivots
          (fun i ↦ crossoverMicroscopicTestPoint ((l n+1:ℕ):ℝ) W' (a n) (d n i))).toReal /
          ginibreMicroscopicDividedScale (k+1) (W'*(l n+1)) := by
    subst W'
    exact crossoverBulkFiniteDividedDensity_eq_calibrated (l n) (r n) (k+1) (a n) (d n) hW
  let Z (w : ℕ) (i : F) := crossoverMicroscopicTestPoint (l n+1) (w:ℝ) (a n) (d n i)
  let density (w : ℕ) := (schurFlagFiniteDividedDensity (e n) (i₀ n) (Z w)).toReal
  let scale (w : ℕ) := ginibreMicroscopicDividedScale (k+1) (w*(l n+1))
  have hNW : N n=W n := (hN n).trans (Nat.add_comm _ _)
  have hEq : density (N n)/scale (N n) =
      crossoverBulkFiniteDividedDensity (l n) (r n) (k+1) (a n) (d n) := by
    have hc := (hCal (N n) (hN n) (hWidth n)).symm
    simp only [Nat.cast_add,Nat.cast_one] at hc
    exact hc
  change ((density (W n):ℂ)/(scale (W n):ℂ)).re=_
  rw [← Complex.ofReal_div,Complex.ofReal_re,← hNW]
  exact hEq

private theorem tendsto_crossoverInterleave_half : Tendsto (fun n : ℕ ↦ n/2) atTop atTop := by
  refine tendsto_atTop.2 fun N ↦ (eventually_ge_atTop (2*N)).mono fun n hn ↦ ?_
  omega

set_option maxHeartbeats 7200000 in
/-- Uniqueness of the multiplier for two moving centers with the same
limit follows by alternating the two sequences at each matrix size. -/
theorem eq_crossoverBulkFiniteDivided_multipliers
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a b : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (haBulk : ∀ n,δ≤1-‖a n‖^2) (hbBulk : ∀ n,δ≤1-‖b n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (d : F→ℂ) (hd : (diagonal d).trace=0)
    (hτ₀ : 0<crossoverEffectiveRatio τ a₀) (hCan : (crossoverCenterCanonicalLimit k hτ₀ d).re≠0)
    (θ θ' : ℝ)
    (h₁ : Tendsto (fun n ↦ crossoverBulkFiniteDividedDensity (1+L n) (r n) (k+1) (a n) d)
      atTop (𝓝 (θ*(crossoverCenterCanonicalLimit k hτ₀ d).re)))
    (h₂ : Tendsto (fun n ↦ crossoverBulkFiniteDividedDensity (1+L n) (r n) (k+1) (b n) d)
      atTop (𝓝 (θ'*(crossoverCenterCanonicalLimit k hτ₀ d).re))) :
    θ=θ' := by
  let s n := if n%2=0 then a (n/2) else b (n/2)
  have hs : Tendsto s atTop (𝓝 a₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tendsto_crossoverInterleave_half.eventually (Metric.tendsto_nhds.mp ha ε hε),
      tendsto_crossoverInterleave_half.eventually (Metric.tendsto_nhds.mp hb ε hε)] with n h₁ h₂
    unfold s
    split_ifs <;> assumption
  have hsBulk n : δ≤1-‖s n‖^2 := by unfold s; split_ifs <;> first | exact haBulk _ | exact hbBulk _
  obtain ⟨ρ,hρ⟩ := exists_tendsto_crossoverBulkFiniteDivided_trace_zero_movingOffsets hδ hδ₁ hτ
    s a₀ hs hA hsBulk (fun n ↦ r (n/2)) (fun n ↦ L (n/2)) (hr.comp tendsto_crossoverInterleave_half)
    (hL.comp tendsto_crossoverInterleave_half) (fun n ↦ hSize _) (fun n ↦ hRank _)
    (hRatio.comp tendsto_crossoverInterleave_half)
  have hEven : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by change n≤2*n; omega) tendsto_id
  have hOdd : Tendsto (fun n : ℕ ↦ 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by omega) hEven
  have h₁' := (hρ (fun _ ↦ d) d tendsto_const_nhds (fun _ ↦ hd) hd).comp hEven
  have h₂' := (hρ (fun _ ↦ d) d tendsto_const_nhds (fun _ ↦ hd) hd).comp hOdd
  have hE (n : ℕ) : (2*n)/2=n := by omega
  have hO (n : ℕ) : (2*n+1)/2=n := by omega
  have hmE (n : ℕ) : (2*n)%2=0 := by omega
  have hmO (n : ℕ) : (2*n+1)%2≠0 := by omega
  have hEq₁ := tendsto_nhds_unique h₁ (h₁'.congr fun n ↦ by
    change crossoverBulkFiniteDividedDensity (1+L ((2*n)/2)) (r ((2*n)/2)) (k+1) (s (2*n)) d = _
    simp only [s,hE,hmE,ite_true])
  have hEq₂ := tendsto_nhds_unique h₂ (h₂'.congr fun n ↦ by
    change crossoverBulkFiniteDividedDensity (1+L ((2*n+1)/2)) (r ((2*n+1)/2)) (k+1) (s (2*n+1)) d = _
    simp only [s,hO,hmO,ite_false])
  exact mul_right_cancel₀ hCan (hEq₁.trans hEq₂.symm)

set_option maxHeartbeats 8000000 in
theorem exists_tendstoLocallyUniformly_crossoverBulkFiniteDivided_of_positive_sample
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (hτ₀ : 0<crossoverEffectiveRatio τ a₀)
    (x : F→ℂ) (hx : (diagonal x).trace=0) (hCan : 0<(crossoverCenterCanonicalLimit k hτ₀ x).re) :
    ∃ θ≥(0:ℝ),TendstoLocallyUniformly
      (fun n ↦ crossoverBulkFiniteDividedDensity (1+L n) (r n) (k+1) (a n))
      (fun x ↦ θ*(crossoverCenterCanonicalLimit k hτ₀ x).re) atTop := by
  obtain ⟨θ,hθ⟩ := exists_tendsto_crossoverBulkFiniteDivided_trace_zero_movingOffsets hδ hδ₁ hτ
    a a₀ ha hA hBulk r L hr hL hSize hRank hRatio
  have hX := hθ (fun _ ↦ x) x tendsto_const_nhds (fun _ ↦ hx) hx
  have hNN : 0≤θ*(crossoverCenterCanonicalLimit k hτ₀ x).re := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hX
    intro n
    have hW : k+1≤1+r n := by have := hRank n; omega
    rw [crossoverBulkFiniteDividedDensity_eq_calibrated _ _ _ _ _ hW]
    exact div_nonneg ENNReal.toReal_nonneg
      (ginibreMicroscopicDividedScale_pos _ (by positivity)).le
  refine ⟨θ,nonneg_of_mul_nonneg_left hNN hCan,?_⟩
  apply tendstoLocallyUniformly_of_movingOffset
  intro d₀ d hd
  let l n := 1+L n
  let W n := r n+1
  let xN n (i : F) := d n i-crossoverMicroscopicOffsetMean (d n)
  let x₀ (i : F) := d₀ i-crossoverMicroscopicOffsetMean d₀
  let b n := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (crossoverMicroscopicOffsetMean (d n))
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr)
  obtain ⟨hb,hBBulk,hxN,hxNt,hx₀,hEq⟩ := tendsto_crossoverBulkMovingOffset_recenter k hδ
    (fun n ↦ (l n+1:ℝ)) (fun n ↦ (W n:ℝ))
    (fun n ↦ le_add_of_nonneg_left (Nat.cast_nonneg (l n))) hWide a a₀ ha hA d d₀ hd
  let b' n := if δ/2≤1-‖b n‖^2 then b n else 0
  have hbb : b'=ᶠ[atTop] b := hBBulk.mono fun n hn ↦ by
    change δ/2≤1-‖b n‖^2 at hn
    simp only [b',ite_eq_left hn]
  have hb' : Tendsto b' atTop (𝓝 a₀) := hb.congr' hbb.symm
  have hbBulk n : δ/2≤1-‖b' n‖^2 := by
    unfold b'
    split_ifs with h
    · exact h
    · simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
      linarith only [hδ₁]
  have hδ' : δ/2≤1 := by linarith only [hδ₁]
  have hA' : δ/2≤1-‖a₀‖^2 := by linarith only [hδ,hA]
  obtain ⟨θ',hθ'⟩ := exists_tendsto_crossoverBulkFiniteDivided_trace_zero_movingOffsets
    (half_pos hδ) hδ' hτ b' a₀ hb' hA' hbBulk r L hr hL hSize hRank hRatio
  have heq : θ=θ' := eq_crossoverBulkFiniteDivided_multipliers (half_pos hδ) hδ' hτ a b' a₀ ha hb'
    hA' (fun n ↦ by linarith only [hδ,hBulk n]) hbBulk r L hr hL hSize hRank hRatio x hx hτ₀ hCan.ne'
    θ θ' hX (hθ' (fun _ ↦ x) x tendsto_const_nhds (fun _ ↦ hx) hx)
  have hValue : (crossoverCenterCanonicalLimit k hτ₀ x₀).re=(crossoverCenterCanonicalLimit k hτ₀ d₀).re := by
    simpa only [x₀,sub_eq_add_neg] using
      crossoverCenterCanonicalLimit_translate k hτ₀ d₀ (-crossoverMicroscopicOffsetMean d₀)
  have hM := hθ' xN x₀ hxN hxNt hx₀
  change Tendsto _ atTop (𝓝 (θ'*(crossoverCenterCanonicalLimit k hτ₀ x₀).re)) at hM
  rw [← heq,hValue] at hM
  refine hM.congr' (hbb.mono fun n hn ↦ ?_)
  have hR : k+1≤1+r n := by have := hRank n; omega
  have hz : (fun i ↦ crossoverMicroscopicTestPoint ((l n+1:ℕ):ℝ) ((1+r n:ℕ):ℝ) (b' n) (xN n i)) =
      fun i ↦ crossoverMicroscopicTestPoint ((l n+1:ℕ):ℝ) ((1+r n:ℕ):ℝ) (a n) (d n i) := by
    funext i
    rw [hn]
    simpa only [Nat.cast_add,Nat.cast_one,W,b,xN,add_comm (1:ℝ)] using (hEq n i).symm
  change crossoverBulkFiniteDividedDensity (l n) (r n) (k+1) (b' n) (xN n)=
    crossoverBulkFiniteDividedDensity (l n) (r n) (k+1) (a n) (d n)
  rw [crossoverBulkFiniteDividedDensity_eq_calibrated _ _ _ _ _ hR,
    crossoverBulkFiniteDividedDensity_eq_calibrated _ _ _ _ _ hR]
  rw [hz]

end NHBandPoisson
