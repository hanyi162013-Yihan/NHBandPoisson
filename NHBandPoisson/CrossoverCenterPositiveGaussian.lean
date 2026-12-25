module

public import NHBandPoisson.CrossoverCenterPositiveSecondGaussian

/-! The complete scalar positive center trace-log converges in mean
to minus three sixteenths per unit aspect on the pinned Gaussian law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

set_option maxHeartbeats 7500000 in
private theorem integrable_centerPositiveTraceSquare_reference {l : ℕ} (w : ℕ→ℝ) {W : ℝ} (hW : 0≤W) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let ν := Measure.pi (fun _ : Fin (l+1) ↦ gaussianReal 0 1)
    Integrable (fun x ↦ ((G⁻¹*crossoverCenterScalarPositiveLinear
      (crossoverRankOneReferenceIncrement w W false x))^2).trace) (ν.prod ν) := by
  intro G ν
  let L := crossoverScalarPositiveEdgeLinearEntries
  let F u v := crossoverWeightedPairLagSum w W (crossoverCenterScalarPositiveStencilLag (l:=l) u v) 0 false false
  let X (u v : ℤ×ℤ×ℚ) x := ((u.2.2:ℂ)/9*((v.2.2:ℂ)/9))*F u v x
  have hI (u v : ℤ×ℤ×ℚ) : Integrable (X u v) (ν.prod ν) :=
    (integrable_crossoverWeightedPairLagSum w W (crossoverCenterScalarPositiveStencilLag (l:=l) u v)
      0 false false).const_mul _
  refine (integrable_list_sum_complex (ν.prod ν) L (fun u x ↦ (L.map fun v ↦ X u v x).sum)
    (fun u _ ↦ integrable_list_sum_complex (ν.prod ν) L (X u) (fun v _ ↦ hI u v))).congr ?_
  filter_upwards with x
  let b := crossoverRankOneReferenceIncrement w W false x
  have h := trace_sq_ginibreCenterInverse_mul_scalarPositiveLinear b
  simpa only [b,crossoverCenterPositivePair_reference l w hW x,X,F,crossoverWeightedPairLagSum,Int.cast_zero,add_zero,L]
    using h.symm

set_option maxHeartbeats 7500000 in
theorem integrable_centerPositiveTraceLog_reference {l : ℕ} (w : ℕ→ℝ) {W : ℝ} (hW : 0≤W) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let ν := Measure.pi (fun _ : Fin (l+1) ↦ gaussianReal 0 1)
    Integrable (fun x ↦ let b := crossoverRankOneReferenceIncrement w W false x
      crossoverEdgeTraceLogCoefficient G (crossoverCenterScalarPositiveLinear b) (crossoverCenterScalarPositiveSecond b))
      (ν.prod ν) := by
  intro G ν
  refine (integrable_crossoverWeightedPairLagSum w W (crossoverCenterPositiveTraceLogLag (l:=l))
    0 false false).congr ?_
  filter_upwards with x
  let b := crossoverRankOneReferenceIncrement w W false x
  have h := crossoverEdgeTraceLogCoefficient_center_positive_scalar_eq_lag b
  simpa only [b,crossoverCenterPositivePair_reference l w hW x,crossoverWeightedPairLagSum,Int.cast_zero,add_zero]
    using h.symm

set_option maxHeartbeats 11000000 in
theorem tendsto_integral_norm_crossoverEdgeTraceLogCoefficient_center_positive_gaussian (l : ℕ→ℕ)
    (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop) {τ : ℝ}
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
    let ν n := Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ∫ x, ‖
      let G := ginibreFlatAugmentedSiteEdge (l n+1) 0
      let b := crossoverRankOneReferenceIncrement (w n) (W n) false x
      crossoverEdgeTraceLogCoefficient G (crossoverCenterScalarPositiveLinear b) (crossoverCenterScalarPositiveSecond b)-
        ((-3*τ/16:ℝ):ℂ)‖ ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  intro w ν
  let μ n := Measure.prod (ν n) (ν n)
  let G n := ginibreFlatAugmentedSiteEdge (l n+1) 0
  let b (n : ℕ) (x : (Fin (l n+1)→ℝ)×(Fin (l n+1)→ℝ)) := crossoverRankOneReferenceIncrement (w n) (W n) false x
  let A n x := crossoverCenterScalarPositiveLinear (b n x)
  let B n x := crossoverCenterScalarPositiveSecond (b n x)
  let Q n x := crossoverEdgeTraceLogCoefficient (G n) (A n x) (B n x)
  let X n x := (((G n)⁻¹*A n x)^2).trace
  let Y n x := ((G n)⁻¹*B n x).trace
  let v := 3*Real.sqrt 3/2
  let c : ℂ := ((τ*crossoverScalarEdgeTraceSquare crossoverScalarPositiveEdgeLinearEntries:ℝ):ℂ)
  let d : ℂ := ((τ*crossoverScalarPositiveEdgeSecondTrace v (Real.sqrt 3-2) (v/9):ℝ):ℂ)
  have hX : ∀ᶠ n in atTop, Integrable (X n) (μ n) :=
    (hW.eventually_ge_atTop 0).mono fun n hn ↦ integrable_centerPositiveTraceSquare_reference (w n) hn
  have hQ : ∀ᶠ n in atTop, Integrable (Q n) (μ n) :=
    (hW.eventually_ge_atTop 0).mono fun n hn ↦ integrable_centerPositiveTraceLog_reference (w n) hn
  have hY : ∀ᶠ n in atTop, Integrable (Y n) (μ n) := by
    filter_upwards [hQ,hX] with n hn hxn
    refine (hn.add (hxn.div_const 2)).congr ?_
    filter_upwards with x
    change (Q n x+X n x/2)=Y n x
    unfold Q X Y crossoverEdgeTraceLogCoefficient
    ring
  have hXC : Tendsto (fun n ↦ ∫ x, ‖X n x-c‖ ∂μ n) atTop (𝓝 0) :=
    tendsto_integral_norm_crossoverCenterPositiveTraceSquareGaussian l hl W hW hAspect
  have hYC : Tendsto (fun n ↦ ∫ x, ‖Y n x-d‖ ∂μ n) atTop (𝓝 0) :=
    tendsto_integral_norm_crossoverCenterPositiveSecondTraceGaussian l hl W hW hAspect
  let D n x := -((1:ℂ)/2)*X n x
  let e := -((1:ℂ)/2)*c
  have hDC : Tendsto (fun n ↦ ∫ x, ‖D n x-e‖ ∂μ n) atTop (𝓝 0) :=
    tendsto_integral_norm_sub_complex_mul μ (fun _ ↦ -((1:ℂ)/2)) (-((1:ℂ)/2)) tendsto_const_nhds X c hX hXC
  have hSum := tendsto_integral_norm_sub_list_sum_complex μ [false,true]
    (fun s ↦ if s then D else Y) (fun s ↦ if s then e else d)
    (fun s _ ↦ by
      cases s
      · simpa only [Bool.false_eq_true,ite_false] using hY
      · exact hX.mono fun n hn ↦ hn.const_mul _)
    (fun s _ ↦ by
      cases s
      · simpa only [Bool.false_eq_true,ite_false] using hYC
      · exact hDC)
  have hc : d+e=((-3*τ/16:ℝ):ℂ) := by
    have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hv : v/9=1/(2*Real.sqrt 3) := by
      have hSq := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
      unfold v
      field_simp [hs]
      nlinarith only [hSq]
    have h₀ : crossoverScalarPositiveEdgeSecondTrace v (Real.sqrt 3-2) (v/9)-
        crossoverScalarEdgeTraceSquare crossoverScalarPositiveEdgeLinearEntries/2 = -(3:ℝ)/16 := by
      rw [hv]
      exact crossoverScalarPositiveEdgeTraceLogQuadratic_critical
    have h₁ := congrArg Complex.ofReal h₀
    push_cast at h₁
    unfold d e c
    push_cast
    linear_combination (τ:ℂ)*h₁
  refine hSum.congr fun n ↦ ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Bool.false_eq_true,ite_true,ite_false,add_zero,hc]
  apply integral_congr_ae
  filter_upwards with x
  change ‖Y n x+D n x-((-3*τ/16:ℝ):ℂ)‖=‖Q n x-((-3*τ/16:ℝ):ℂ)‖
  congr 2
  unfold Q Y D X crossoverEdgeTraceLogCoefficient
  ring

end NHBandPoisson
