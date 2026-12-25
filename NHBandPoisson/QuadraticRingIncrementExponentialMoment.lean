module

public import NHBandPoisson.QuadraticRingIncrementCubeTail
public import NHBandPoisson.AbsoluteExponentialMoments

/-! Gaussian increment moments have bounds uniform in length and width
when the increments are multiplied by the square root of width. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 3800000 in
theorem lintegral_exp_abs_quadraticRingGaussianIncrementLaw_le {q δ W : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W)
    (k : ℕ) (j : Fin (k+1)) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (Real.sqrt W*|y.val j|))
      ∂(quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))) ≤
      ENNReal.ofReal (2*Real.exp (1/(2*(2*δ/9)))) := by
  let μ := quadraticRingReferenceGaussian q W (k+1)
  let F := Prod.fst ∘ (addRingMeanEquiv k).symm
  let X (x : EuclideanSpace ℝ (Fin (k+1))) := quadraticRingCenteredIncrement x j
  let t := Real.sqrt W
  let a := 2*δ/9
  let c := (1/(W*a):ℝ).toNNReal
  have hF : Measurable F := measurable_fst.comp (addRingMeanEquiv k).symm.continuous.measurable
  have hX (x : EuclideanSpace ℝ (Fin (k+1))) : (F x).val j = X x :=
    congrArg (fun y : RingIncrements (k+1) ↦ y.val j) (addRingMeanEquiv_symm_fst k x)
  have hMeas : Measurable X := by
    unfold X
    simp_rw [centeredIncrement_eq_inner_indicator]
    exact (innerSL ℝ _).continuous.measurable
  have hReadAbs : Measurable (fun y : RingIncrements (k+1) ↦ |y.val j|) :=
    continuous_abs.measurable.comp (((continuous_apply j).comp continuous_subtype_val).measurable)
  have hRead : Measurable (fun y : RingIncrements (k+1) ↦ ENNReal.ofReal (Real.exp (t*|y.val j|))) :=
    ENNReal.measurable_ofReal.comp (hReadAbs.const_mul t).exp
  have hS : HasSubgaussianMGF X c μ :=
    hasSubgaussianMGF_quadraticRingCenteredIncrement hq hδ hδ' hBulk hW j
  have hc : (c:ℝ) = 1/(W*a) := Real.coe_toNNReal _ (by unfold a; positivity)
  have hSigned (s : ℝ) (hs : s^2 = W) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (s*X x)) ∂μ) ≤ ENNReal.ofReal (Real.exp (1/(2*a))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hS.integrable_exp_mul s)
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change mgf X μ s ≤ _
    exact (hS.mgf_le s).trans_eq (by rw [hc,hs]; congr 1; field_simp)
  have h₂ : t^2 = W := Real.sq_sqrt hW.le
  change (∫⁻ y, ENNReal.ofReal (Real.exp (t*|y.val j|)) ∂(μ.map F)) ≤ _
  rw [lintegral_map hRead hF]
  simp_rw [hX]
  refine (lintegral_exp_abs_le_signed_sum μ hMeas t).trans ?_
  refine (add_le_add (hSigned t h₂) (hSigned (-t) (by rwa [neg_sq]))).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),← two_mul]

end NHBandPoisson
