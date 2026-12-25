module

public import NHBandPoisson.LinearFunctionalGaussianSplit
public import NHBandPoisson.BoundedJointResampling
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A stable observable decouples from a linear coordinate when the
coordinate split is asymptotically a Gaussian product and its
inverse-Hessian perturbation vanishes in the increment one-norm. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

set_option maxHeartbeats 11200000 in
theorem tendsto_stableRingJointTest_resamplingError_zero_of_linearFunctionalSplit
    (L : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (P : ∀ n, ProbabilityMeasure (RingIncrements (L n)))
    (F : ∀ n, RingIncrements (L n) →L[ℝ] ℝ) (v : ∀ n, RingIncrements (L n))
    (hV : ∀ n, 0 < F n (v n))
    (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (hTV : Tendsto (fun n ↦
      let T := linearFunctionalSplit (F n) (v n) (hV n).ne' (a n) (ha n).ne'
      let μ := (P n : Measure (RingIncrements (L n))).map T
      tvDist μ (γ.prod (μ.map Prod.snd))) atTop (𝓝 0))
    (hSize : Tendsto (fun n ↦ (∑ i, |(v n).val i|)/(a n*F n (v n))) atTop (𝓝 0))
    (G : ∀ n, RingIncrements (L n) × ℝ → ℝ) (hG : ∀ n, Measurable (G n))
    {B : ℝ} (hB : 0 ≤ B) (hGB : ∀ n p, |G n p| ≤ B)
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωm : Monotone ω) (hω₀ : ω 0 = 0)
    (hStable : ∀ n x y t, |G n (x,t)-G n (y,t)| ≤ ω (∑ i, |x.val i-y.val i|)) :
    Tendsto (fun n ↦
      ∫ y, G n (y,a n*F n y)-(∫ x, G n (y,x) ∂γ) ∂(P n : Measure (RingIncrements (L n))))
      atTop (𝓝 0) := by
  let J (n : ℕ) := ↥(F n).ker
  let T (n : ℕ) := linearFunctionalSplit (F n) (v n) (hV n).ne' (a n) (ha n).ne'
  let μ (n : ℕ) := (P n : Measure (RingIncrements (L n))).map (T n)
  let ν (n : ℕ) := (μ n).map Prod.snd
  let C (n : ℕ) := (∑ i, |(v n).val i|)/(a n*F n (v n))
  let E (n : ℕ) (x : ℝ) := min (2*B) (ω (|x| * C n))
  have hC (n : ℕ) : 0 ≤ C n := div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_pos (ha n) (hV n)).le
  have hE (n : ℕ) : Continuous (E n) :=
    continuous_const.min (hω.comp (continuous_abs.mul_const _))
  have hE₀ (n : ℕ) (x : ℝ) : 0 ≤ E n x := by
    refine le_min (by positivity) ?_
    rw [← hω₀]
    exact hωm (mul_nonneg (abs_nonneg _) (hC n))
  have hE₂ : Tendsto (fun n ↦ ∫ x, E n x ∂γ) atTop (𝓝 0) := by
    have hPt (x : ℝ) : Tendsto (fun n ↦ E n x) atTop (𝓝 0) := by
      have h := hSize.const_mul |x|
      rw [mul_zero] at h
      let A (y : ℝ) := min (2*B) (ω y)
      have hA : Continuous A := continuous_const.min hω
      have hZ : A 0 = 0 := by simp [A,hω₀,show 0 ≤ 2*B by positivity]
      rw [← hZ]
      exact (hA.tendsto 0).comp h
    have h := tendsto_integral_filter_of_dominated_convergence (μ := γ) (fun _ ↦ 2*B)
      (Eventually.of_forall fun n ↦ (hE n).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hE₀ n x)]
        exact min_le_left _ _)
      (integrable_const _) (ae_of_all _ hPt)
    simpa only [integral_zero] using h
  let V (n : ℕ) (y : RingIncrements (L n)) := G n (y,a n*F n y)-(∫ x, G n (y,x) ∂γ)
  let D (n : ℕ) := ∫ y, V n y ∂(P n : Measure (RingIncrements (L n)))
  let U (n : ℕ) := (2*B)*tvDist (μ n) (γ.prod (ν n))+2*(∫ x, E n x ∂γ)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := (hTV.const_mul (2*B)).add (hE₂.const_mul 2)
    simpa only [mul_zero,add_zero] using h
  have hBound (n : ℕ) : |D n| ≤ U n := by
    let G₀ (p : (ℝ × J n) × ℝ) := G n ((T n).symm p.1,p.2)
    let R (p : J n × ℝ) := G n (p.1.val,p.2)
    have hT : Measurable (T n) := (T n).continuous.measurable
    have hP : IsProbabilityMeasure (μ n) :=
      (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (ν n) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hP
    have hErr (p : ℝ × J n) (x : ℝ) : |G₀ (p,x)-R (p.2,x)| ≤ E n p.1 := by
      let y := (T n).symm p
      let z := p.2.val
      let s := p.1/(a n*F n (v n))
      have hy : y = z+s • v n := linearFunctionalSplit_symm_apply _ _ _ _ _ _
      have hDist : (∑ i, |y.val i-z.val i|) = |p.1| * C n := by
        have he (i : Fin (L n)) : y.val i-z.val i = s*(v n).val i := by
          rw [hy]
          change z.val i+s*(v n).val i-z.val i = _
          ring
        simp_rw [he,abs_mul,← Finset.mul_sum]
        unfold s C
        rw [abs_div,abs_of_pos (mul_pos (ha n) (hV n)),div_mul_eq_mul_div,mul_div_assoc]
      apply le_min
      · exact (abs_sub _ _).trans ((add_le_add (hGB n (y,x)) (hGB n (z,x))).trans_eq (by ring))
      · exact (hStable n y z x).trans_eq (congrArg ω hDist)
    have hG₀ : Measurable G₀ := (hG n).comp
      (((T n).symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
    have hR : Measurable R := (hG n).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
    have hRes := abs_integral_joint_sub_average_le_of_resampling (μ n) γ (ν n)
      hG₀ hR (hE n).measurable (fun _ ↦ hGB n _) (fun _ ↦ hGB n _)
      (fun x ↦ ⟨hE₀ n x,min_le_left _ _⟩) hErr
    have hV₀ : Measurable (V n) := ((hG n).comp (measurable_id.prodMk ((F n).continuous.const_mul _).measurable)).sub
      (hG n).stronglyMeasurable.integral_prod_right'.measurable
    have hEq (p : ℝ × J n) : G₀ (p,p.1)-(∫ x, G₀ (p,x) ∂γ) = V n ((T n).symm p) := by
      have he := linearFunctionalSplit_fst (F n) (v n) (hV n).ne' (a n) (ha n).ne' ((T n).symm p)
      change (T n ((T n).symm p)).1 = a n*F n ((T n).symm p) at he
      rw [ContinuousLinearEquiv.apply_symm_apply] at he
      simp only [G₀,V,← he]
    simp_rw [hEq] at hRes
    have hInt := integral_map (μ := (P n : Measure (RingIncrements (L n)))) hT.aemeasurable
      (hV₀.comp (T n).symm.continuous.measurable).aestronglyMeasurable
    have hInt' : (∫ p, V n ((T n).symm p) ∂μ n) = D n := by
      simpa only [μ,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,D] using hInt
    change |∫ p, V n ((T n).symm p) ∂μ n| ≤ U n at hRes
    rwa [hInt'] at hRes
  have hLo := hU.neg
  rw [neg_zero] at hLo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hU
    (fun n ↦ (abs_le.mp (hBound n)).1) (fun n ↦ (abs_le.mp (hBound n)).2)

end NHBandPoisson
