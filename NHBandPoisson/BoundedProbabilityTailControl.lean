module

public import NHBandPoisson.NonnegativeProbabilityPowerTail
public import NHBandPoisson.RealDensitySignedTailLaplace
public import NHBandPoisson.RealWassersteinOne

/-! A uniform tail error on a bounded interval bounds both power
moment errors and the Wasserstein distance. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem integrable_pow_of_ae_mem_nonnegative_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 b) (k : ℕ) : Integrable (fun x : ℝ ↦ x^k) μ := by
  have hM : Measurable (fun x : ℝ ↦ x^k) := (continuous_id.pow k).measurable
  apply Integrable.of_bound hM.aestronglyMeasurable (b^k)
  filter_upwards [hμ] with x hx
  rw [Real.norm_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_pow_left₀ hx.1 hx.2 k

private theorem measureReal_Ioi_eq_zero_of_ae_le {μ : Measure ℝ} {b t : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ≤ b) (ht : b ≤ t) : μ.real (Ioi t) = 0 := by
  have h : μ (Ioi t) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    (hμ.mono fun _ hx ↦ not_lt_of_ge (hx.trans ht))
  rw [measureReal_def,h,ENNReal.toReal_zero]

set_option maxHeartbeats 5300000 in
theorem integral_weighted_abs_tail_sub_and_moment_le_of_boundedSupport
    {P Q : ProbabilityMeasure ℝ} {b δ : ℝ} (hb : 0 ≤ b)
    (hP : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc 0 b)
    (hQ : ∀ᵐ x ∂(Q : Measure ℝ), x ∈ Icc 0 b)
    (hEst : ∀ t : ℝ, |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)| ≤ δ) (k : ℕ) :
    (∫ t in Ioi (0:ℝ), ((k:ℝ)+1)*t^k*|(P : Measure ℝ).real (Ioi t)-
      (Q : Measure ℝ).real (Ioi t)|) ≤ δ*b^(k+1) ∧
    |(∫ x : ℝ, x^(k+1) ∂(P : Measure ℝ))-(∫ x : ℝ, x^(k+1) ∂(Q : Measure ℝ))| ≤ δ*b^(k+1) := by
  let A (t : ℝ) := (P : Measure ℝ).real (Ioi t)
  let C (t : ℝ) := (Q : Measure ℝ).real (Ioi t)
  let w (t : ℝ) := ((k:ℝ)+1)*t^k
  let F (t : ℝ) := w t*|A t-C t|
  let G (t : ℝ) := w t*A t-w t*C t
  have hw (t : ℝ) (ht : 0 ≤ t) : 0 ≤ w t := by unfold w; positivity
  have hPI := integrable_and_integral_pow_eq_weighted_tail P (hP.mono fun _ hx ↦ hx.1) k
    (integrable_pow_of_ae_mem_nonnegative_Icc hP (k+1))
  have hQI := integrable_and_integral_pow_eq_weighted_tail Q (hQ.mono fun _ hx ↦ hx.1) k
    (integrable_pow_of_ae_mem_nonnegative_Icc hQ (k+1))
  have hG : IntegrableOn G (Ioi 0) := hPI.1.sub hQI.1
  have he (t : ℝ) (ht : 0 ≤ t) : |G t| = F t := by
    unfold G F
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw t ht)]
  have hF : IntegrableOn F (Ioi 0) := hG.abs.congr
    ((ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono fun t ht ↦ he t (le_of_lt ht))
  have hEq : (∫ t in Ioc (0:ℝ) b, F t) = ∫ t in Ioi (0:ℝ), F t := by
    symm
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self
    exact ae_of_all _ fun t ht ↦ by
      have hT : b < t := by
        by_contra hn
        exact ht.2 ⟨ht.1,le_of_not_gt hn⟩
      have hAz : A t = 0 := measureReal_Ioi_eq_zero_of_ae_le (hP.mono fun _ hx ↦ hx.2) hT.le
      have hCz : C t = 0 := measureReal_Ioi_eq_zero_of_ae_le (hQ.mono fun _ hx ↦ hx.2) hT.le
      simp only [F,hAz,hCz,sub_self,abs_zero,mul_zero]
  have hWI : IntegrableOn (fun t : ℝ ↦ δ*w t) (Ioc 0 b) := by
    have hc : Continuous w := (continuous_id.pow k).const_mul _
    exact (hc.intervalIntegrable 0 b).1.const_mul δ
  have hBnd : (∫ t in Ioi (0:ℝ), F t) ≤ δ*b^(k+1) := by
    rw [← hEq]
    calc
      _ ≤ ∫ t in Ioc (0:ℝ) b, δ*w t :=
        setIntegral_mono_on (hF.mono_set Ioc_subset_Ioi_self) hWI measurableSet_Ioc fun t ht ↦ by
          unfold F
          exact (mul_le_mul_of_nonneg_left (hEst t) (hw t (show 0 < t from ht.1).le)).trans_eq (mul_comm _ _)
      _ = _ := by
        rw [integral_const_mul,← intervalIntegral.integral_of_le hb]
        unfold w
        rw [intervalIntegral_natSucc_mul_pow]
  refine ⟨hBnd,?_⟩
  rw [hPI.2,hQI.2,← integral_sub hPI.1 hQI.1]
  change |∫ t in Ioi (0:ℝ), G t| ≤ _
  refine (abs_integral_le_integral_abs.trans_eq ?_).trans hBnd
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ he t (le_of_lt ht)


theorem toReal_realWassersteinOne_le_of_uniform_tail_boundedSupport {P Q : ProbabilityMeasure ℝ}
    {b δ : ℝ} (hb : 0 ≤ b)
    (hP : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc 0 b)
    (hQ : ∀ᵐ x ∂(Q : Measure ℝ), x ∈ Icc 0 b)
    (hEst : ∀ t : ℝ, |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)| ≤ δ) :
    (realWassersteinOne P Q).toReal ≤ δ*b := by
  have hP₀ : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x := hP.mono fun _ hx ↦ hx.1
  have hQ₀ : ∀ᵐ x ∂(Q : Measure ℝ), 0 ≤ x := hQ.mono fun _ hx ↦ hx.1
  have hPI : Integrable id (P : Measure ℝ) := by
    change Integrable (fun t : ℝ ↦ t) (P : Measure ℝ)
    simpa only [pow_one] using integrable_pow_of_ae_mem_nonnegative_Icc hP 1
  have hQI : Integrable id (Q : Measure ℝ) := by
    change Integrable (fun t : ℝ ↦ t) (Q : Measure ℝ)
    simpa only [pow_one] using integrable_pow_of_ae_mem_nonnegative_Icc hQ 1
  let F (t : ℝ) := |(P : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)|
  have hEq : (∫ t in Ioi (0:ℝ), F t) = ∫ t, F t := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht hNo
    have ht' : t < 0 := lt_of_le_of_ne (le_of_not_gt hNo) ht
    unfold F
    rw [measureReal_Ioi_eq_one_of_ae_nonneg_at_neg _ hP₀ ht',
      measureReal_Ioi_eq_one_of_ae_nonneg_at_neg _ hQ₀ ht',sub_self,abs_zero]
  rw [toReal_realWassersteinOne_eq_integral_abs_tail_sub P Q
    (integrable_measureReal_Ioi_sub_of_nonnegativeSupport _ _ hP₀ hQ₀ hPI hQI),← hEq]
  simpa only [F,Nat.cast_zero,zero_add,pow_zero,one_mul,pow_one] using
    (integral_weighted_abs_tail_sub_and_moment_le_of_boundedSupport hb hP hQ hEst 0).1

end NHBandPoisson
