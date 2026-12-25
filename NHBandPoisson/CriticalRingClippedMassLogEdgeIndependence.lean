module

public import NHBandPoisson.CriticalRingEigenlineLogEdgeLaw
public import NHBandPoisson.RingScaledMassReadoutStability
public import NHBandPoisson.BoundedProductResampling
public import NHBandPoisson.QuadraticRingMassIncrementMoments
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded tests of the microscopic log increment decouple from a
clipped mass observation at any deterministic location on the ring. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

set_option maxHeartbeats 9000000 in
theorem tendsto_clippedRingMass_logEdge_productError_zero_of_near_origin
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (t : ℕ → unitInterval) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    {g : ℝ → ℝ} (hg : Measurable g) (hgB : ∀ x, |g x| ≤ C) :
    Tendsto (fun n ↦
      let W : ℝ := (m n+2:ℕ)
      let L := k n+1
      let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements L))
      let F (y : RingIncrements L) := min (ringScaledBlockMassReadout L W y (t n)) B
      let X := ringScaledLogIncrementCoordinate W (0:Fin L)
      (∫ y, F y*g (X y) ∂P)-(∫ y, F y ∂P)*
        (∫ x, g x ∂gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal)) atTop (𝓝 0) := by
  obtain ⟨v,hV,hNorm,hVLo,hTV⟩ := exists_tendsto_tvDist_rightEigenlineCoordinateProduct_near_origin
    m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let L (n : ℕ) := k n+1
  let P (n : ℕ) := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (L n)))
  let γ := gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
  let F (n : ℕ) (y : RingIncrements (L n)) := min (ringScaledBlockMassReadout (L n) (W n) y (t n)) B
  let X (n : ℕ) := ringScaledLogIncrementCoordinate (W n) (0:Fin (L n))
  let D (n : ℕ) := (∫ y, F n y*g (X n y) ∂P n)-(∫ y, F n y ∂P n)*(∫ x, g x ∂γ)
  let J (n : ℕ) := RingCoordinateKernel (0:Fin (L n))
  let c (n : ℕ) := Real.sqrt (W n)
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hc (n : ℕ) : 0 < c n := Real.sqrt_pos.mpr (hW n)
  let T (n : ℕ) := ringCoordinateSplit 0 (v n) (hV n).ne' (c n) (hc n).ne'
  let μ (n : ℕ) := (P n).map (T n)
  let ν (n : ℕ) := (μ n).map Prod.snd
  let E (n : ℕ) (x : ℝ) := min B ((Real.exp (2*(1008*|x|/c n))-1)*B)
  have hE (n : ℕ) : Continuous (E n) := by
    unfold E
    exact continuous_const.min (((Real.continuous_exp.comp
      ((continuous_abs.const_mul 1008).div_const _ |>.const_mul 2)).sub continuous_const).mul_const B)
  have hE₀ (n : ℕ) (x : ℝ) : 0 ≤ E n x := by
    unfold E
    have h : 0 ≤ 2*(1008*|x|/c n) := by positivity [hc n]
    exact le_min hB (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h)) hB)
  have hELim : Tendsto (fun n ↦ ∫ x, E n x ∂γ) atTop (𝓝 0) := by
    have hCLim : Tendsto c atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
    have hPt (x : ℝ) : Tendsto (fun n ↦ E n x) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp hCLim).const_mul (2*(1008*|x|))
      rw [mul_zero] at h
      let u (y : ℝ) := min B ((Real.exp y-1)*B)
      have hu : Continuous u := continuous_const.min ((Real.continuous_exp.sub continuous_const).mul_const _)
      have h' := (hu.tendsto 0).comp h
      have h0 : u 0 = 0 := by simp [u,hB]
      rw [h0] at h'
      refine h'.congr fun n ↦ ?_
      change u ((2*(1008*|x|))*(c n)⁻¹) = u (2*(1008*|x|/c n))
      congr 1
      ring
    have h' := tendsto_integral_filter_of_dominated_convergence (μ := γ) (fun _ ↦ B)
      (Eventually.of_forall fun n ↦ (hE n).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hE₀ n x)]
        exact min_le_left _ _)
      (integrable_const _) (ae_of_all _ hPt)
    simpa only [integral_zero] using h'
  have hBnd (n : ℕ) : |D n| ≤ (2*B*C)*tvDist (μ n) (γ.prod (ν n))+(2*C)*(∫ x, E n x ∂γ) := by
    let Fₙ (p : ℝ × J n) := F n ((T n).symm p)
    let Rₙ (y : J n) := F n y.val
    have hP₀ : IsProbabilityMeasure (μ n) :=
      (Measure.isProbabilityMeasure_map_iff (T n).continuous.measurable.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (ν n) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hP₀
    have hL : 0 < L n := Nat.succ_pos _
    have hF : Continuous (F n) := ((continuous_eval_const (t n)).comp
      (continuous_ringScaledBlockMassReadout hL (W n))).min continuous_const
    have hF₀ (y : RingIncrements (L n)) : 0 ≤ F n y := by
      apply le_min _ hB
      exact (ringScaledBlockMassPath_pos hL _ _ _).le
    have hFB (y : RingIncrements (L n)) : |F n y| ≤ B := by
      rw [abs_of_nonneg (hF₀ y)]
      exact min_le_right _ _
    have hErr (p : ℝ × J n) : |Fₙ p-Rₙ p.2| ≤ E n p.1 := by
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
      have hNear := abs_clipped_ringScaledBlockMassReadout_sub_le hL (hW n) y b (t n) hB
      apply le_min
      · change |F n y-F n b| ≤ B
        have h₁ : F n y ≤ B := min_le_right _ _
        have h₂ : F n b ≤ B := min_le_right _ _
        exact abs_le.mpr ⟨by linarith only [hF₀ y,h₂],by linarith only [hF₀ b,h₁]⟩
      · refine hNear.trans ?_
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hS (by norm_num))) _) hB
    have hRes := abs_integral_mul_sub_product_le_of_resampling (μ n) γ (ν n)
      (hF.measurable.comp (T n).symm.continuous.measurable)
      (hF.measurable.comp measurable_subtype_coe) hg (hE n).measurable hB hC
      (fun p : ℝ × J n ↦ hFB ((T n).symm p)) (fun y : J n ↦ hFB y.val) hgB
      (fun x ↦ ⟨hE₀ n x,(min_le_left _ _).trans (by linarith only [hB])⟩) hErr
    have h₁ : (∫ p, Fₙ p*g p.1 ∂μ n) = ∫ y, F n y*g (X n y) ∂P n := by
      have hG : Measurable (fun p : ℝ × J n ↦ Fₙ p*g p.1) :=
        (hF.measurable.comp (T n).symm.continuous.measurable).mul (hg.comp measurable_fst)
      change (∫ p, Fₙ p*g p.1 ∂(P n).map (T n)) = _
      rw [integral_map (T n).continuous.measurable.aemeasurable hG.aestronglyMeasurable]
      simp only [Fₙ,T,ringCoordinateSplit_fst,ContinuousLinearEquiv.symm_apply_apply]
      rfl
    have h₂ : (∫ p, Fₙ p ∂μ n) = ∫ y, F n y ∂P n := by
      change (∫ p, Fₙ p ∂(P n).map (T n)) = _
      have hFₙ : Measurable Fₙ := hF.measurable.comp (T n).symm.continuous.measurable
      rw [integral_map (T n).continuous.measurable.aemeasurable hFₙ.aestronglyMeasurable]
      simp only [Fₙ,ContinuousLinearEquiv.symm_apply_apply]
    change |(∫ p, Fₙ p*g p.1 ∂μ n)-(∫ p, Fₙ p ∂μ n)*(∫ x, g x ∂γ)| ≤ _ at hRes
    rw [h₁,h₂] at hRes
    exact hRes
  let U (n : ℕ) := (2*B*C)*tvDist (μ n) (γ.prod (ν n))+(2*C)*(∫ x, E n x ∂γ)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := (hTV.const_mul (2*B*C)).add (hELim.const_mul (2*C))
    simpa only [mul_zero,add_zero] using h
  have hLo := hU.neg
  rw [neg_zero] at hLo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hU
    (fun n ↦ (abs_le.mp (hBnd n)).1) (fun n ↦ (abs_le.mp (hBnd n)).2)

end NHBandPoisson
