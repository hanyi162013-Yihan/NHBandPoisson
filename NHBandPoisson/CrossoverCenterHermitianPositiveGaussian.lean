module

public import NHBandPoisson.CrossoverCenterHermitianPositiveTraceLog
public import NHBandPoisson.CrossoverCenterPositiveGaussian

/-! The pure positive center Hessian converges in mean under the
pinned Hermitian Frobenius tangent reference at each fixed rank. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ProbabilityTheory Kronecker

namespace NHBandPoisson

set_option maxHeartbeats 12500000 in
theorem tendsto_integral_norm_crossoverEdgeTraceLogCoefficient_center_hermitian_positive_gaussian
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let w n := crossoverPinnedScalarFilter (l n+1) (crossoverScalarARWeight 0 (l n+1))
    let ν n := Measure.pi (fun _ : Fin (l n+1) ↦ gaussianReal 0 1)
    let μ n := Measure.pi (fun _ : Fin (k+1)×Fin (k+1) ↦ (ν n).prod (ν n))
    Tendsto (fun n ↦ ∫ x, ‖
      let b p := crossoverRankOneReferenceIncrement (w n) (W n) false (x p)
      let X i := crossoverCompactFrobeniusCoordinates (k+1) (fun p ↦ b p i)
      let Q i := crossoverCenterHermitianPositiveLocalQuadratic (X ((finRotate (l n+1)).symm i)) (X i)
      let K := ginibreFlatAugmentedSiteEdge (l n+1) 0 ⊗ₖ
        (1:Matrix (Fin (k+1)×Fin (k+1)) (Fin (k+1)×Fin (k+1)) ℂ)
      crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • X i))
        (crossoverCenterSpatialCovariancePerturbation Q)-((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ)‖
        ∂μ n) atTop (𝓝 0) := by
  intro w ν μ
  let ι := Fin (k+1)×Fin (k+1)
  let a : ℂ := ((k+1:ℕ):ℂ)
  let c : ℂ := ((-3*τ/16:ℝ):ℂ)
  let Q (n : ℕ) (x : (Fin (l n+1)→ℝ)×(Fin (l n+1)→ℝ)) :=
    let b := crossoverRankOneReferenceIncrement (w n) (W n) false x
    crossoverEdgeTraceLogCoefficient (ginibreFlatAugmentedSiteEdge (l n+1) 0)
      (crossoverCenterScalarPositiveLinear b) (crossoverCenterScalarPositiveSecond b)
  have hc : a*(∑ _ : ι,c)=((-3*τ*((k+1:ℕ):ℝ)^3/16:ℝ):ℂ) := by
    simp only [ι,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul]
    unfold a c
    push_cast
    ring
  have hT : Tendsto (fun n ↦ ∫ x, ‖Q n x-c‖ ∂(ν n).prod (ν n)) atTop (𝓝 0) :=
    tendsto_integral_norm_crossoverEdgeTraceLogCoefficient_center_positive_gaussian l hl W hW hAspect
  have hUpper : Tendsto (fun n ↦ ‖a‖*((k+1:ℕ):ℝ)^2 *
      ∫ x, ‖Q n x-c‖ ∂(ν n).prod (ν n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hT.const_mul (‖a‖*((k+1:ℕ):ℝ)^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)
  · filter_upwards [hW.eventually_ge_atTop 0] with n hn
    let D x := ‖Q n x-c‖
    have hI : Integrable (fun x ↦ Q n x-c) ((ν n).prod (ν n)) :=
      (integrable_centerPositiveTraceLog_reference (w n) hn).sub (integrable_const c)
    have hMP (p : ι) : MeasurePreserving (Function.eval p) (μ n) ((ν n).prod (ν n)) :=
      measurePreserving_eval (fun _ : ι ↦ (ν n).prod (ν n)) p
    have hDI (p : ι) : Integrable (fun x ↦ D (x p)) (μ n) :=
      (hMP p).integrable_comp_of_integrable hI.norm
    have hEval (p : ι) : (∫ x, D (x p) ∂μ n)=∫ z, D z ∂(ν n).prod (ν n) := by
      have hA : AEStronglyMeasurable D (Measure.map (Function.eval p) (μ n)) := by
        rw [(hMP p).map_eq]
        exact hI.norm.aestronglyMeasurable
      rw [← integral_map (hMP p).measurable.aemeasurable hA,(hMP p).map_eq]
    simp only [crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frobenius,← hc]
    change (∫ x, ‖a*(∑ p : ι,Q n (x p))-a*(∑ _ : ι,c)‖ ∂μ n)≤_
    simp only [← mul_sub,← Finset.sum_sub_distrib,norm_mul]
    have hNorm : Integrable (fun x ↦ ‖a‖*‖∑ p : ι,(Q n (x p)-c)‖) (μ n) :=
      ((integrable_finsetSum _ fun p _ ↦ (hMP p).integrable_comp_of_integrable hI).norm).const_mul _
    have hSum : Integrable (fun x ↦ ‖a‖*∑ p : ι,D (x p)) (μ n) :=
      (integrable_finsetSum _ fun p _ ↦ hDI p).const_mul _
    refine (integral_mono hNorm hSum (fun x ↦ ?_)).trans_eq ?_
    · exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg a)
    · rw [integral_const_mul,integral_finsetSum _ (fun p _ ↦ hDI p)]
      simp only [hEval,ι,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul,D]
      ring

end NHBandPoisson
