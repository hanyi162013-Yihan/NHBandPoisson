module

public import NHBandPoisson.CrossoverCenterPositiveSquareGaussian

/-! The two local products in the second positive trace converge in
mean to the lag-zero and lag-one stationary covariances. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

set_option maxHeartbeats 7000000 in
theorem tendsto_integral_norm_crossoverScalarPairLagAverageLimit (l : ℕ→ℕ)
    (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop) {τ : ℝ}
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (j : ℤ) (b c : Bool) :
    let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
    let ν n := Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ∫ x, ‖(crossoverScalarPairLagAverage (w n) (W n) (Int.cast j) b c x:ℂ)-
      (crossoverScalarPairLagAverageLimit 0 τ j b c:ℂ)‖ ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  let a (n : ℕ) (i : Fin (l n+1)) : ℂ := if i=0 then 1 else 0
  let a₀ (i : ℤ) : ℂ := if i=0 then 1 else 0
  have hA : ∀ᶠ n in atTop, ∀ i, ‖a n i‖≤1*(1/2:ℝ)^(cyclicBlockDistance i 0) := by
    refine .of_forall fun n i ↦ ?_
    by_cases hi : i=0
    · subst i
      simp [a,cyclicBlockDistance_self]
    · simp only [a,hi,ite_false,norm_zero,one_mul]
      positivity
  have hA₀ (i : ℤ) : Tendsto (fun n ↦ a n (Int.cast i)) atTop (𝓝 (a₀ i)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_fin_intCast_eq_zero_iff l hl i] with n hn
    simp only [a,a₀,hn]
  have h := tendsto_integral_norm_crossoverWeightedPairLagSum_sub
    (by norm_num : (0:ℝ)<1) le_rfl le_rfl (by norm_num : (0:ℝ)≤1-1)
    (fun _ ↦ 0) W tendsto_const_nhds (by simp) l hl hW hAspect a a₀
    (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1) hA hA₀ j b c
  simpa only [crossoverWeightedPairLagSum,a,a₀,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,zero_add,tsum_ite_eq] using h

private theorem integrable_crossoverScalarPairLagAverage_complex {l : ℕ}
    (w : ℕ→ℝ) (W : ℝ) (j : Fin (l+1)) (b c : Bool) :
    let ν := Measure.pi (fun _ : Fin (l+1) ↦ gaussianReal 0 1)
    Integrable (fun x ↦ (crossoverScalarPairLagAverage w W j b c x:ℂ)) (Measure.prod ν ν) := by
  intro ν
  have h := (integrable_crossoverScalarPairLagAverage_sub w W j b c).add
    (integrable_const (crossoverScalarPairLagAverageMean w W j b c))
  exact Complex.ofRealCLM.integrable_comp (h.congr (ae_of_all _ (fun x ↦ sub_add_cancel _ _)))

private def positiveSecondCoeff (g₀ g₁ g₂ : ℂ) (b : Bool) : ℂ :=
  if b then -(5/81)*g₀-(2/81)*(g₁+g₂) else (2/81)*g₀+(1/648)*(g₁+g₂)

set_option maxHeartbeats 8800000 in
theorem tendsto_integral_norm_crossoverCenterPositiveSecondTraceGaussian (l : ℕ→ℕ)
    (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop) {τ : ℝ}
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
    let ν n := Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)
    let v := 3*Real.sqrt 3/2
    Tendsto (fun n ↦ ∫ x, ‖
      let G := ginibreFlatAugmentedSiteEdge (l n+1) 0
      let b := crossoverRankOneReferenceIncrement (w n) (W n) false x
      (G⁻¹*crossoverCenterScalarPositiveSecond b).trace-
        ((τ*crossoverScalarPositiveEdgeSecondTrace v (Real.sqrt 3-2) (v/9):ℝ):ℂ)‖
      ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  intro w ν v
  let μ n := Measure.prod (ν n) (ν n)
  let r := Real.sqrt 3-2
  let G n := ginibreFlatAugmentedSiteEdge (l n+1) 0
  let a (b : Bool) n := positiveSecondCoeff ((G n)⁻¹ (.inr 0) (.inr 0))
    ((G n)⁻¹ (.inr 1) (.inr 0)) ((G n)⁻¹ (.inr (-1)) (.inr 0)) b
  let a₀ (b : Bool) := positiveSecondCoeff v (r*v:ℝ) (r*v:ℝ) b
  let j (b : Bool) : ℤ := if b then 1 else 0
  let F (b : Bool) (n : ℕ) (x : (Fin (l n+1)→ℝ)×(Fin (l n+1)→ℝ)) :=
    (crossoverScalarPairLagAverage (w n) (W n) (Int.cast (j b)) false false x:ℂ)
  let c (b : Bool) : ℂ := crossoverScalarPairLagAverageLimit 0 τ (j b) false false
  have hInv (i : ℤ) : Tendsto (fun n ↦ (G n)⁻¹ (.inr (Int.cast i)) (.inr 0)) atTop
      (𝓝 ((r^i.natAbs*v:ℝ):ℂ)) := by
    have h := tendsto_crossoverRankOneFlatAugmentedInverse_int_lag
      (by norm_num : (0:ℝ)<1) le_rfl (fun _ ↦ 0) 0 tendsto_const_nhds
      (by simp) (.of_forall (fun _ : ℕ ↦ by simp)) l hl (fun _ ↦ 0) false false i
    simpa only [G,ginibreSiteEdgeLabel,Bool.false_eq_true,ite_false,zero_add,
      crossoverRankOneInfiniteFlatAugmentedInverse,crossoverRankOneInfiniteFlatEdgeInverse,
      norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,one_mul,
      crossoverScalarARParameter_critical,crossoverScalarInfiniteVariance_critical,r,v] using h
  have hA (b : Bool) : Tendsto (a b) atTop (𝓝 (a₀ b)) := by
    have h₀ := hInv 0
    have h₁ := hInv 1
    have h₂ := hInv (-1)
    norm_num only [Int.cast_zero,Int.cast_one,Int.cast_neg,Int.natAbs_zero,Int.natAbs_one,Int.natAbs_neg,
      pow_zero,pow_one,one_mul] at h₀ h₁ h₂
    cases b
    · exact (h₀.const_mul _).add ((h₁.add h₂).const_mul _)
    · exact (h₀.const_mul _).sub ((h₁.add h₂).const_mul _)
  have hF (b : Bool) (n : ℕ) : Integrable (F b n) (μ n) :=
    integrable_crossoverScalarPairLagAverage_complex (w n) (W n) (Int.cast (j b)) false false
  have hSum := tendsto_integral_norm_sub_list_sum_complex μ [false,true]
    (fun b n x ↦ a b n*F b n x) (fun b ↦ a₀ b*c b)
    (fun b _ ↦ .of_forall fun n ↦ (hF b n).const_mul _)
    (fun b _ ↦ tendsto_integral_norm_sub_complex_mul μ (a b) (a₀ b) (hA b) (F b) (c b)
      (.of_forall (hF b)) (tendsto_integral_norm_crossoverScalarPairLagAverageLimit l hl W hW hAspect
        (j b) false false))
  have hC : a₀ false*c false+a₀ true*c true=
      ((τ*crossoverScalarPositiveEdgeSecondTrace v r (v/9):ℝ):ℂ) := by
    rw [crossoverScalarPositiveEdgeSecondTrace_eq]
    simp only [a₀,c,j,positiveSecondCoeff,ite_true,crossoverScalarPairLagAverageLimit,
      Int.natAbs_one,pow_one,r,v,
      crossoverScalarARParameter_critical,crossoverScalarInfiniteVariance_critical]
    push_cast
    ring
  refine hSum.congr' ?_
  filter_upwards [hW.eventually_ge_atTop 0] with n hn
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hC]
  apply integral_congr_ae
  filter_upwards with x
  let b := crossoverRankOneReferenceIncrement (w n) (W n) false x
  have hT := trace_ginibreCenterInverse_mul_scalarPositiveSecond b
  change ((G n)⁻¹*crossoverCenterScalarPositiveSecond b).trace=_ at hT
  have h₀ : (∑ i, (b i)^2)=crossoverScalarPairLagAverage (w n) (W n) 0 false false x := by
    have h := crossoverCenterPositivePair_reference (l n) (w n) hn x 0
    simp only [add_zero] at h
    simp only [← Complex.ofReal_mul,← Complex.ofReal_sum] at h
    simp only [← pow_two] at h
    exact Complex.ofReal_injective h
  have h₁ : (∑ i, b i*b (finRotate (l n+1) i))=
      crossoverScalarPairLagAverage (w n) (W n) 1 false false x := by
    have h := crossoverCenterPositivePair_reference (l n) (w n) hn x 1
    simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,← finRotate_apply] at h
    exact Complex.ofReal_injective h
  rw [hT,h₀,h₁]
  congr 1
  simp only [a,F,j,positiveSecondCoeff,ite_true,Int.cast_one]
  push_cast
  ring

end NHBandPoisson
