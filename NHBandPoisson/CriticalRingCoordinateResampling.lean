module

public import NHBandPoisson.CriticalRingEigenlineLogEdgeLaw
public import NHBandPoisson.BoundedJointResampling
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Observables stable under an ℓ¹ perturbation of the increments
decouple from a single microscopic logarithmic edge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

set_option maxHeartbeats 9000000 in
theorem tendsto_stableRingJointTest_logEdge_resamplingError_zero_of_near_origin
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (G : ∀ n, RingIncrements (k n+1) × ℝ → ℝ) (hG : ∀ n, Measurable (G n))
    {B : ℝ} (hB : 0 ≤ B) (hGB : ∀ n p, |G n p| ≤ B)
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωm : Monotone ω) (hω₀ : ω 0 = 0)
    (hStable : ∀ n x y t, |G n (x,t)-G n (y,t)| ≤ ω (∑ i, |x.val i-y.val i|)) :
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let L := k n+1
      let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements L))
      let X := ringScaledLogIncrementCoordinate W (0:Fin L)
      ∫ y, G n (y,X y)-(∫ x, G n (y,x) ∂gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨v,hV,hNorm,hVLo,hTV⟩ := exists_tendsto_tvDist_rightEigenlineCoordinateProduct_near_origin
    m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let L (n : ℕ) := k n+1
  let P (n : ℕ) := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (L n)))
  let γ := gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
  let X (n : ℕ) := ringScaledLogIncrementCoordinate (W n) (0:Fin (L n))
  let D (n : ℕ) := ∫ y, G n (y,X n y)-(∫ x, G n (y,x) ∂γ) ∂P n
  let J (n : ℕ) := RingCoordinateKernel (0:Fin (L n))
  let c (n : ℕ) := Real.sqrt (W n)
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hc (n : ℕ) : 0 < c n := Real.sqrt_pos.mpr (hW n)
  let T (n : ℕ) := ringCoordinateSplit 0 (v n) (hV n).ne' (c n) (hc n).ne'
  let μ (n : ℕ) := (P n).map (T n)
  let ν (n : ℕ) := (μ n).map Prod.snd
  let E (n : ℕ) (x : ℝ) := min (2*B) (ω (1008*|x|/c n))
  have hE (n : ℕ) : Continuous (E n) :=
    continuous_const.min (hω.comp ((continuous_abs.const_mul _).div_const _))
  have hE₀ (n : ℕ) (x : ℝ) : 0 ≤ E n x := by
    refine le_min (by positivity) ?_
    rw [← hω₀]
    exact hωm (by positivity [hc n])
  have hELim : Tendsto (fun n ↦ ∫ x, E n x ∂γ) atTop (𝓝 0) := by
    have hCLim : Tendsto c atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
    have hPt (x : ℝ) : Tendsto (fun n ↦ E n x) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp hCLim).const_mul (1008*|x|)
      rw [mul_zero] at h
      let u (y : ℝ) := min (2*B) (ω y)
      have hu : Continuous u := continuous_const.min hω
      have h' := (hu.tendsto 0).comp h
      have h0 : u 0 = 0 := by simp [u,hω₀,show 0 ≤ 2*B by positivity]
      rw [h0] at h'
      simpa only [u,E,Function.comp_def,div_eq_mul_inv] using h'
    have h' := tendsto_integral_filter_of_dominated_convergence (μ := γ) (fun _ ↦ 2*B)
      (Eventually.of_forall fun n ↦ (hE n).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hE₀ n x)]
        exact min_le_left _ _)
      (integrable_const _) (ae_of_all _ hPt)
    simpa only [integral_zero] using h'
  have hBnd (n : ℕ) : |D n| ≤ (2*B)*tvDist (μ n) (γ.prod (ν n))+2*(∫ x, E n x ∂γ) := by
    let Gₙ (p : (ℝ × J n) × ℝ) := G n ((T n).symm p.1,p.2)
    let Rₙ (p : J n × ℝ) := G n (p.1.val,p.2)
    have hP₀ : IsProbabilityMeasure (μ n) :=
      (Measure.isProbabilityMeasure_map_iff (T n).continuous.measurable.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (ν n) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hP₀
    have hErr (p : ℝ × J n) (x : ℝ) : |Gₙ (p,x)-Rₙ (p.2,x)| ≤ E n p.1 := by
      let y := (T n).symm p
      let b := p.2.val
      let s := p.1/(c n*(v n).val 0)
      let d := ∑ i, |y.val i-b.val i|
      have hy : y = b+s • v n := ringCoordinateSplit_symm_apply _ _ _ _ _ _
      have hD : d = |s| * (∑ i, |(v n).val i|) := by
        have he (i : Fin (L n)) : y.val i-b.val i = s*(v n).val i := by
          rw [hy]
          change b.val i+s*(v n).val i-b.val i = _
          ring
        simp_rw [d,he,abs_mul,Finset.mul_sum]
      have hVn : (∑ i, |(v n).val i|) ≤ 1008*(v n).val 0 :=
        (hNorm n).trans (by linarith only [hVLo n])
      have hS : d ≤ 1008*|p.1|/c n := by
        rw [hD]
        refine (mul_le_mul_of_nonneg_left hVn (abs_nonneg _)).trans_eq ?_
        dsimp [s]
        rw [abs_div,abs_of_pos (mul_pos (hc n) (hV n))]
        field_simp [(hc n).ne',(hV n).ne']
      apply le_min
      · refine (abs_sub _ _).trans ((add_le_add (hGB n (y,x)) (hGB n (b,x))).trans_eq ?_)
        ring
      · exact (hStable n y b x).trans (hωm hS)
    have hGₙ : Measurable Gₙ := (hG n).comp
      (((T n).symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
    have hRₙ : Measurable Rₙ := (hG n).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
    have hRes := abs_integral_joint_sub_average_le_of_resampling (μ n) γ (ν n)
      hGₙ hRₙ (hE n).measurable
      (fun p : (ℝ × J n) × ℝ ↦ hGB n ((T n).symm p.1,p.2))
      (fun p : J n × ℝ ↦ hGB n (p.1.val,p.2))
      (fun x ↦ ⟨hE₀ n x,min_le_left _ _⟩) hErr
    let H (p : ℝ × J n) := Gₙ (p,p.1)-(∫ x, Gₙ (p,x) ∂γ)
    have hH : Measurable H := (hGₙ.comp (measurable_id.prodMk measurable_fst)).sub
      hGₙ.stronglyMeasurable.integral_prod_right'.measurable
    change |∫ p, H p ∂(P n).map (T n)| ≤ _ at hRes
    rw [integral_map (T n).continuous.measurable.aemeasurable hH.aestronglyMeasurable] at hRes
    have hEq (y : RingIncrements (L n)) : H (T n y) = G n (y,X n y)-(∫ x, G n (y,x) ∂γ) := by
      simp only [H,Gₙ,ContinuousLinearEquiv.symm_apply_apply,T,ringCoordinateSplit_fst]
      rfl
    simp_rw [hEq] at hRes
    exact hRes
  let U (n : ℕ) := (2*B)*tvDist (μ n) (γ.prod (ν n))+2*(∫ x, E n x ∂γ)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := (hTV.const_mul (2*B)).add (hELim.const_mul 2)
    simpa only [mul_zero,add_zero] using h
  have hLo := hU.neg
  rw [neg_zero] at hLo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hU
    (fun n ↦ (abs_le.mp (hBnd n)).1) (fun n ↦ (abs_le.mp (hBnd n)).2)

end NHBandPoisson
