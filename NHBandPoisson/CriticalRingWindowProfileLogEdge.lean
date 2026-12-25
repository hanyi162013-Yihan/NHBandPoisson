module

public import NHBandPoisson.CriticalRingWindowClippedProfileLogEdge
public import NHBandPoisson.CriticalRingExpectedGridMoments
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A physical microscopic log edge becomes Gaussian independently
of any weak subsequential limit of the full critical mass profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def nearOriginRingMicroscopicGaussianProbability : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal,inferInstance⟩

def ringWindowMassProfileLogEdgeProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) :
    ProbabilityMeasure (Path × ℝ) :=
  (ringWindowScaledMassProbability (W := W) k left U).map
    (fun f ↦ (f,ringPathScaledLogEdge k (W:ℝ) 0 f))

theorem abs_integral_ringProfileLogEdgeResamplingTest_sub_clipped_le
    (k : ℕ) (W : ℝ) (P : Measure Path) [IsProbabilityMeasure P]
    {M B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    {H : Path × ℝ → ℝ} (hH : Measurable H) (hHB : ∀ p, |H p| ≤ B)
    (hMom : Integrable (fun f ↦ ‖f‖^2) P) :
    let H' (p : Path × ℝ) := H (clipRingMassPath M p.1,p.2)
    |(∫ f, ringProfileLogEdgeResamplingTest k W H f ∂P)-
      (∫ f, ringProfileLogEdgeResamplingTest k W H' f ∂P)| ≤
      (4*B/M^2)*(∫ f, ‖f‖^2 ∂P) := by
  intro H'
  let G := ringProfileLogEdgeResamplingTest k W H
  let G' := ringProfileLogEdgeResamplingTest k W H'
  have hH' : Measurable H' := hH.comp
    (((lipschitzWith_clipRingMassPath M).continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable G := measurable_ringProfileLogEdgeResamplingTest _ _ hH
  have hG' : Measurable G' := measurable_ringProfileLogEdgeResamplingTest _ _ hH'
  have hGB (f : Path) : |G f| ≤ 2*B := abs_ringProfileLogEdgeResamplingTest_le _ _ hHB f
  have hG'B (f : Path) : |G' f| ≤ 2*B := abs_ringProfileLogEdgeResamplingTest_le _ _
    (fun p ↦ hHB (clipRingMassPath M p.1,p.2)) f
  change |(∫ f, G f ∂P)-(∫ f, G' f ∂P)| ≤ _
  rw [← integral_sub (integrable_of_measurable_abs_le hG hGB) (integrable_of_measurable_abs_le hG' hG'B),
    ← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hMom.const_mul _) (ae_of_all _ fun f ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases h : ‖f‖ ≤ M
  · have hEq : G f=G' f := by
      simp only [G,G',ringProfileLogEdgeResamplingTest,H',clipRingMassPath_eq_self h]
    rw [hEq,sub_self,abs_zero]
    positivity
  · have hSq : M^2 ≤ ‖f‖^2 := pow_le_pow_left₀ hM.le (le_of_not_ge h) 2
    calc
      _ ≤ 2*B+2*B := (abs_sub _ _).trans (add_le_add (hGB f) (hG'B f))
      _ = (4*B/M^2)*M^2 := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSq (by positivity)

set_option maxHeartbeats 7500000 in
theorem eventually_integral_ringWindowProfile_logEdge_sub_average_lt
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {B : ℝ} (hB : 0 ≤ B) {H : Path × ℝ → ℝ} {K : ℝ≥0}
    (hH : LipschitzWith K H) (hHB : ∀ p, |H p| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ left : Bool,
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure Path)
      |∫ f, ringProfileLogEdgeResamplingTest (k n) ((m n+2:ℕ):ℝ) H f ∂P| < ε := by
  have hR := (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨C,hC,hMom⟩ := exists_eventually_integral_ringWindowGridJointMoment_le
    m k hk hK hWidth hA zero_le_one hUpper r hr hr' hR U hU hSub hCount 2 0 0
  have hPow : Tendsto (fun x : ℝ ↦ x^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hLim : Tendsto (fun x : ℝ ↦ (4*B/x^2)*C) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp hPow).const_mul (4*B)).mul_const C
    simpa only [mul_zero,zero_mul,div_eq_mul_inv,Function.comp_def] using h
  obtain ⟨M,hM,hSmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hLim.eventually (Iio_mem_nhds (by positivity : 0 < ε/2)))).exists
  have hClip := eventually_integral_ringWindow_clippedProfile_logEdge_sub_average_le
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount
    hM.le hB hH hHB (by positivity : 0 < ε/2)
  filter_upwards [hMom,hClip] with n hn hcl left P
  let H' (p : Path × ℝ) := H (clipRingMassPath M p.1,p.2)
  have hN : Integrable (fun f ↦ ‖f‖^2) P ∧ (∫ f, ‖f‖^2 ∂P) ≤ C := by
    have he : ringBlockMassJointMomentReadout (k n+1) 2 0 0 = fun f : Path ↦ ‖f‖^2 := by
      funext f
      simp only [ringBlockMassJointMomentReadout,pow_zero,mul_one]
    simpa only [he] using hn left
  have hAp := abs_integral_ringProfileLogEdgeResamplingTest_sub_clipped_le (k n) ((m n+2:ℕ):ℝ)
    P hM hB hH.continuous.measurable hHB hN.1
  let a := ∫ f, ringProfileLogEdgeResamplingTest (k n) ((m n+2:ℕ):ℝ) H f ∂P
  let b := ∫ f, ringProfileLogEdgeResamplingTest (k n) ((m n+2:ℕ):ℝ) H' f ∂P
  have h₁ : |a-b| < ε/2 :=
    (hAp.trans (mul_le_mul_of_nonneg_left hN.2 (by positivity))).trans_lt hSmall
  have h₂ : |b| ≤ ε/2 := hcl left
  change |a| < ε
  have hEq : a = (a-b)+b := by ring
  rw [hEq]
  exact (abs_add_le _ _).trans_lt (by linarith only [h₁,h₂])

theorem integral_ringWindowProfileLogEdge_sub_integral_prod
    {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ)
    {H : Path × ℝ → ℝ} (hH : Measurable H) {B : ℝ} (hHB : ∀ p, |H p| ≤ B) :
    let P := ringWindowScaledMassProbability (W := W) k left U
    (∫ p, H p ∂(ringWindowMassProfileLogEdgeProbability (W := W) k left U : Measure (Path × ℝ)))-
      (∫ p, H p ∂(P.prod nearOriginRingMicroscopicGaussianProbability : Measure (Path × ℝ))) =
      ∫ f, ringProfileLogEdgeResamplingTest k (W:ℝ) H f ∂(P : Measure Path) := by
  intro P
  let μ := (P : Measure Path)
  let γ := (nearOriginRingMicroscopicGaussianProbability : Measure ℝ)
  let X := ringPathScaledLogEdge k (W:ℝ) 0
  let F (f : Path) := (f,X f)
  let A (f : Path) := ∫ x, H (f,x) ∂γ
  have hF : Measurable F := measurable_id.prodMk (measurable_ringPathScaledLogEdge _ _ _)
  have hA : Measurable A := hH.stronglyMeasurable.integral_prod_right'.measurable
  have hAI : Integrable A μ := integrable_of_measurable_abs_le hA
    (fun f ↦ abs_integral_le_bound_of_forall_abs_le γ (fun x ↦ hHB (f,x)))
  have hQI : Integrable H (μ.prod γ) := integrable_of_measurable_abs_le hH hHB
  have hHI : Integrable (H ∘ F) μ := integrable_of_measurable_abs_le (hH.comp hF) (fun f ↦ hHB (F f))
  change (∫ p, H p ∂μ.map F)-(∫ p, H p ∂μ.prod γ) = ∫ f, (H ∘ F) f-A f ∂μ
  rw [integral_map hF.aemeasurable hH.aestronglyMeasurable,integral_prod _ hQI,integral_sub hHI hAI]
  rfl

set_option maxHeartbeats 9000000 in
theorem tendsto_ringWindowMassProfileLogEdgeProbability_of_profileLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassProfileLogEdgeProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 (Q.prod nearOriginRingMicroscopicGaussianProbability)) := by
  let P (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let S (n : ℕ) := ringWindowMassProfileLogEdgeProbability (W := m n+2) (k n) (left n) (U n)
  let γ := nearOriginRingMicroscopicGaussianProbability
  have hInd : Tendsto (fun n ↦ (P n).prod γ) atTop (𝓝 (Q.prod γ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hQ.prodMk_nhds tendsto_const_nhds)
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  intro H hHB hHL
  obtain ⟨C,hC⟩ := hHB
  obtain ⟨K,hK'⟩ := hHL
  let B := C+|H (0,0)|
  have hB (p : Path × ℝ) : |H p| ≤ B := by
    have h := hC p (0,0)
    rw [Real.dist_eq] at h
    calc
      _ = |(H p-H (0,0))+H (0,0)| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h le_rfl)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (0,0))
  let H' : BoundedContinuousFunction (Path × ℝ) ℝ :=
    ⟨⟨H,hK'.continuous⟩,⟨C,hC⟩⟩
  have hI := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hInd H'
  let D (n : ℕ) := (∫ p, H p ∂(S n : Measure (Path × ℝ)))-
    (∫ p, H p ∂((P n).prod γ : Measure (Path × ℝ)))
  have hD : Tendsto D atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_integral_ringWindowProfile_logEdge_sub_average_lt
      m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount hB₀ hK' hB hε] with n hn
    rw [Real.dist_eq,sub_zero]
    rw [show D n = ∫ f, ringProfileLogEdgeResamplingTest (k n) ((m n+2:ℕ):ℝ) H f ∂(P n : Measure Path) from
      integral_ringWindowProfileLogEdge_sub_integral_prod _ _ _ hK'.continuous.measurable hB]
    exact hn (left n)
  change Tendsto (fun n ↦ ∫ p, H p ∂((P n).prod γ : Measure (Path × ℝ))) atTop
    (𝓝 (∫ p, H p ∂(Q.prod γ : Measure (Path × ℝ)))) at hI
  have h := hD.add hI
  rw [zero_add] at h
  exact h.congr fun n ↦ sub_add_cancel _ _

end NHBandPoisson
