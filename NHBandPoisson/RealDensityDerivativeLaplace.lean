module

public import NHBandPoisson.RealDensityDerivativeSupport
public import NHBandPoisson.SignedLaplaceUniqueness
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Laplace integration by parts multiplies each derivative by
the positive transform argument. The density support makes all
boundary terms at zero vanish. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology Interval ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 2900000 in
theorem integral_exp_neg_mul_derivative_of_zero_below
    {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (hC : Continuous g)
    (hD : ∀ t, HasDerivAt f (g t) t)
    (hF₀ : ∀ t ≤ (0:ℝ), f t = 0) (hG₀ : ∀ t ≤ (0:ℝ), g t = 0)
    {B : ℝ} (hB : ∀ t, |f t| ≤ B) {u : ℝ} (hu : 0 < u) :
    (∫ t, Real.exp (-u*t)*g t) = u*(∫ t, Real.exp (-u*t)*f t) := by
  let E (t : ℝ) := Real.exp (-u*t)
  let F (t : ℝ) := E t*f t
  let K (t : ℝ) := E t*g t-u*(E t*f t)
  have hFC : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hI := integrable_exp_neg_mul_of_integrable_nonnegative_support hf hFC.measurable
    (fun t ht ↦ hF₀ t ht.le) hu.le
  have hJ := integrable_exp_neg_mul_of_integrable_nonnegative_support hg hC.measurable
    (fun t ht ↦ hG₀ t ht.le) hu.le
  have hK : Integrable K := hJ.sub (hI.const_mul u)
  have hDeriv (t : ℝ) : HasDerivAt F (K t) t := by
    have hE : HasDerivAt E ((-u)*E t) t := by
      have h := ((hasDerivAt_id' t).const_mul (-u)).exp
      simpa only [E,id_eq,mul_one,mul_comm] using h
    convert hE.mul (hD t) using 1
    unfold K
    ring
  have h0 : F 0 = 0 := by unfold F; rw [hF₀ 0 le_rfl,mul_zero]
  have hFTC (b : ℝ) : (∫ t in 0..b, K t) = F b := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hDeriv t) hK.intervalIntegrable,h0,sub_zero]
  have hExp : Tendsto E atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hu)).mpr tendsto_id)
  have hF : Tendsto F atTop (𝓝 0) := by
    have h := hExp.mul_const B
    rw [zero_mul] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun t ↦ -(E t * B)) ?_ h ?_ ?_
    · simpa only [neg_zero] using h.neg
    · intro t
      have ht := (abs_le.mp (hB t)).1
      have he := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-u*t)).le
      unfold F E at *
      linarith
    · intro t
      exact mul_le_mul_of_nonneg_left ((abs_le.mp (hB t)).2) (Real.exp_pos _).le
  have hT := intervalIntegral_tendsto_integral_Ioi (μ:=volume) (b:=id) 0 hK.integrableOn tendsto_id
  change Tendsto (fun b : ℝ ↦ ∫ t in 0..b, K t) atTop (𝓝 (∫ t in Ioi 0, K t)) at hT
  simp_rw [hFTC] at hT
  have hZero : (∫ t in Ioi (0:ℝ), K t) = 0 := tendsto_nhds_unique hT hF
  have hEq : (∫ t in Ioi (0:ℝ), K t) = ∫ t, K t := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    by_cases ht : 0 < t
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht)]
      simp [K,hF₀ t (le_of_not_gt ht),hG₀ t (le_of_not_gt ht)]
  rw [hEq] at hZero
  change (∫ t, E t*g t-u*(E t*f t)) = 0 at hZero
  have he : (∫ t, E t*g t-u*(E t*f t)) = (∫ t, E t*g t)-(∫ t, u*(E t*f t)) :=
    integral_sub hJ (hI.const_mul u)
  rw [he,integral_const_mul] at hZero
  exact sub_eq_zero.mp hZero

namespace RealDensityDerivativeChain

theorem integral_exp_neg_mul_value {P : Measure ℝ} [IsProbabilityMeasure P] {m : ℕ}
    (D : RealDensityDerivativeChain P m) (hP : ∀ᵐ x ∂P, 0 ≤ x)
    {j : ℕ} (hj : j ≤ m) {u : ℝ} (hu : 0 < u) :
    (∫ t, Real.exp (-u*t)*D.value j t) = u^j*(∫ t, Real.exp (-u*t) ∂P) := by
  induction j with
  | zero =>
    have hEq := congrArg (fun μ : Measure ℝ ↦ ∫ t, Real.exp (-u*t) ∂μ) D.measure_eq_withDensity
    rw [pow_zero,one_mul,hEq,
      integral_withDensity_eq_integral_toReal_smul (D.bounds 0 hj).translation.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (D.nonneg _),smul_eq_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _)
  | succ k hk =>
    have hA := D.bounds k (by omega)
    have hB := D.bounds (k+1) hj
    rw [integral_exp_neg_mul_derivative_of_zero_below hA.translation.integrable hB.translation.integrable
      hB.continuous (D.hasDeriv k (by omega))
      (fun _ ht ↦ D.value_eq_zero_of_nonpos hP (by omega) ht)
      (fun _ ht ↦ D.value_eq_zero_of_nonpos hP hj ht) hA.pointwise hu,hk (by omega)]
    ring

end RealDensityDerivativeChain

end NHBandPoisson
