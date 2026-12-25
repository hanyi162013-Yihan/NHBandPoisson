module

public import NHBandPoisson.RealDensityDerivativeLaplace
public import NHBandPoisson.ClippedRealProbabilityLaw
public import Mathlib.MeasureTheory.Integral.Layercake

/-! The Laplace transform of a signed upper-tail difference follows
from the density derivatives and the tail integral formula. -/

public noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

theorem integrableOn_measureReal_Ioi_of_nonnegativeSupport
    (P : Measure ℝ) (hP : ∀ᵐ x ∂P, 0 ≤ x) (hI : Integrable id P) :
    IntegrableOn (fun t : ℝ ↦ P.real (Ioi t)) (Ioi 0) := by
  have hM : Measurable (fun t : ℝ ↦ P (Ioi t)) :=
    (show Antitone (fun t : ℝ ↦ P (Ioi t)) from
      fun _ _ hab ↦ measure_mono (Ioi_subset_Ioi hab)).measurable
  apply integrable_toReal_of_lintegral_ne_top hM.aemeasurable
  have h := lintegral_eq_lintegral_meas_lt P hP hI.aemeasurable
  change (∫⁻ t in Ioi (0:ℝ), P (Ioi t)) ≠ ⊤
  change (∫⁻ x, ENNReal.ofReal (id x) ∂P) = ∫⁻ t in Ioi (0:ℝ), P (Ioi t) at h
  rw [← h]
  exact hI.lintegral_lt_top.ne

theorem measureReal_Ioi_eq_one_of_ae_nonneg_at_neg
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP : ∀ᵐ x ∂P, 0 ≤ x)
    {t : ℝ} (ht : t < 0) : P.real (Ioi t) = 1 := by
  have he : Ioi t =ᵐ[P] (univ : Set ℝ) := hP.mono fun x hx ↦
    propext ⟨fun _ ↦ mem_univ x,fun _ ↦ ht.trans_le hx⟩
  rw [measureReal_congr he,probReal_univ]

theorem integrable_measureReal_Ioi_sub_of_nonnegativeSupport
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hQ : ∀ᵐ x ∂Q, 0 ≤ x)
    (hIP : Integrable id P) (hIQ : Integrable id Q) :
    Integrable (fun t : ℝ ↦ P.real (Ioi t)-Q.real (Ioi t)) := by
  let F (t : ℝ) := P.real (Ioi t)-Q.real (Ioi t)
  have hI : IntegrableOn F (Ioi 0) :=
    (integrableOn_measureReal_Ioi_of_nonnegativeSupport P hP hIP).sub
      (integrableOn_measureReal_Ioi_of_nonnegativeSupport Q hQ hIQ)
  have hEq : (Ioi (0:ℝ)).indicator F =ᵐ[volume] F := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
    by_cases h : 0 < t
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from h)]
      have ht₀ : t < 0 := lt_of_le_of_ne (le_of_not_gt h) ht
      simp [F,measureReal_Ioi_eq_one_of_ae_nonneg_at_neg P hP ht₀,
        measureReal_Ioi_eq_one_of_ae_nonneg_at_neg Q hQ ht₀]
  exact (hI.integrable_indicator measurableSet_Ioi).congr hEq

namespace RealDensityDerivativeChain

theorem continuous_measureReal_Ioi {P : Measure ℝ} {m : ℕ}
    (D : RealDensityDerivativeChain P m) : Continuous (fun t ↦ P.real (Ioi t)) := by
  have hD := hasDerivAt_cdf_of_tail_integral (D.bounds 0 (Nat.zero_le m)).continuous D.tailIntegral
  have hC : Continuous (fun t : ℝ ↦ 1-P.real (Ioi t)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have h := (continuous_const (y:=(1:ℝ))).sub hC
  change Continuous (fun t : ℝ ↦ 1-(1-P.real (Ioi t))) at h
  simpa only [sub_sub_cancel] using h

theorem measureReal_Ioi_sub_eq_zero_of_nonpos {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {m n : ℕ}
    (DP : RealDensityDerivativeChain P m) (DQ : RealDensityDerivativeChain Q n)
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hQ : ∀ᵐ x ∂Q, 0 ≤ x) {t : ℝ} (ht : t ≤ 0) :
    P.real (Ioi t)-Q.real (Ioi t) = 0 :=
  eq_zero_on_Iic_of_continuous_of_eq_zero_on_Iio
    (DP.continuous_measureReal_Ioi.sub DQ.continuous_measureReal_Ioi)
    (fun x hx ↦ by
      simp [measureReal_Ioi_eq_one_of_ae_nonneg_at_neg P hP hx,
        measureReal_Ioi_eq_one_of_ae_nonneg_at_neg Q hQ hx]) t ht

set_option maxHeartbeats 2800000 in
theorem integral_exp_neg_mul_measureReal_Ioi_sub {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {m n : ℕ}
    (DP : RealDensityDerivativeChain P m) (DQ : RealDensityDerivativeChain Q n)
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hQ : ∀ᵐ x ∂Q, 0 ≤ x)
    (hIP : Integrable id P) (hIQ : Integrable id Q) {u : ℝ} (hu : 0 < u) :
    u*(∫ t, Real.exp (-u*t)*(P.real (Ioi t)-Q.real (Ioi t))) =
      (∫ t, Real.exp (-u*t) ∂Q)-(∫ t, Real.exp (-u*t) ∂P) := by
  let F (t : ℝ) := P.real (Ioi t)-Q.real (Ioi t)
  let G (t : ℝ) := DQ.value 0 t-DP.value 0 t
  have hFB (t : ℝ) : |F t| ≤ 1 := by
    have h₁ : P.real (Ioi t) ≤ 1 := measureReal_le_one
    have h₂ : Q.real (Ioi t) ≤ 1 := measureReal_le_one
    have h₃ : 0 ≤ P.real (Ioi t) := measureReal_nonneg
    have h₄ : 0 ≤ Q.real (Ioi t) := measureReal_nonneg
    exact abs_le.mpr ⟨by dsimp [F]; linarith,by dsimp [F]; linarith⟩
  have hF₀ (t : ℝ) (ht : t ≤ 0) : F t = 0 :=
    DP.measureReal_Ioi_sub_eq_zero_of_nonpos DQ hP hQ ht
  have hG₀ (t : ℝ) (ht : t ≤ 0) : G t = 0 := by
    simp [G,DQ.value_eq_zero_of_nonpos hQ (Nat.zero_le n) ht,
      DP.value_eq_zero_of_nonpos hP (Nat.zero_le m) ht]
  have hDC (t : ℝ) : HasDerivAt F (G t) t := by
    have h₁ := hasDerivAt_cdf_of_tail_integral (DP.bounds 0 (Nat.zero_le m)).continuous DP.tailIntegral t
    have h₂ := hasDerivAt_cdf_of_tail_integral (DQ.bounds 0 (Nat.zero_le n)).continuous DQ.tailIntegral t
    apply (h₂.sub h₁).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun x ↦ by dsimp [F]; ring
  let BP := DP.bounds 0 (Nat.zero_le m)
  let BQ := DQ.bounds 0 (Nat.zero_le n)
  have h := integral_exp_neg_mul_derivative_of_zero_below
    (integrable_measureReal_Ioi_sub_of_nonnegativeSupport P Q hP hQ hIP hIQ)
    (BQ.translation.integrable.sub BP.translation.integrable) (BQ.continuous.sub BP.continuous)
    hDC hF₀ hG₀ hFB hu
  change _ = u*(∫ t, Real.exp (-u*t)*F t) at h
  change u*(∫ t, Real.exp (-u*t)*F t) = _
  rw [← h]
  change (∫ t, Real.exp (-u*t)*(DQ.value 0 t-DP.value 0 t)) = _
  simp_rw [mul_sub]
  rw [integral_sub
    (integrable_exp_neg_mul_of_integrable_nonnegative_support BQ.translation.integrable
      BQ.translation.measurable (fun _ ht ↦ DQ.value_eq_zero_of_nonpos hQ (Nat.zero_le n) ht.le) hu.le)
    (integrable_exp_neg_mul_of_integrable_nonnegative_support BP.translation.integrable
      BP.translation.measurable (fun _ ht ↦ DP.value_eq_zero_of_nonpos hP (Nat.zero_le m) ht.le) hu.le),
    DQ.integral_exp_neg_mul_value hQ (Nat.zero_le n) hu,DP.integral_exp_neg_mul_value hP (Nat.zero_le m) hu,
    pow_zero,one_mul,one_mul]

set_option maxHeartbeats 3000000 in
theorem measureReal_Ioi_sub_eq_neg_mul_value_of_laplace_factorization {P Q R : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {m n l : ℕ} (DP : RealDensityDerivativeChain P m) (DQ : RealDensityDerivativeChain Q n)
    (DR : RealDensityDerivativeChain R l)
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hQ : ∀ᵐ x ∂Q, 0 ≤ x) (hR : ∀ᵐ x ∂R, 0 ≤ x)
    (hIP : Integrable id P) (hIQ : Integrable id Q)
    {j : ℕ} (hj : j ≤ l) {c : ℝ}
    (hL : ∀ u > (0:ℝ), (∫ x, Real.exp (-u*x) ∂P)-(∫ x, Real.exp (-u*x) ∂Q) =
      c*u^(j+1)*(∫ x, Real.exp (-u*x) ∂R)) (t : ℝ) :
    P.real (Ioi t)-Q.real (Ioi t) = -c*DR.value j t := by
  let F (x : ℝ) := P.real (Ioi x)-Q.real (Ioi x)
  let G (x : ℝ) := c*DR.value j x
  let D (x : ℝ) := F x+G x
  have hB := DR.bounds j hj
  have hFI : Integrable F := integrable_measureReal_Ioi_sub_of_nonnegativeSupport P Q hP hQ hIP hIQ
  have hGI : Integrable G := hB.translation.integrable.const_mul c
  have hF : Continuous F := DP.continuous_measureReal_Ioi.sub DQ.continuous_measureReal_Ioi
  have hG : Continuous G := hB.continuous.const_mul c
  have hF₀ (x : ℝ) (hx : x < 0) : F x = 0 :=
    DP.measureReal_Ioi_sub_eq_zero_of_nonpos DQ hP hQ hx.le
  have hG₀ (x : ℝ) (hx : x < 0) : G x = 0 := by
    unfold G
    rw [DR.value_eq_zero_of_nonpos hR hj hx.le,mul_zero]
  have hD₀ (x : ℝ) (hx : x < 0) : D x = 0 := by
    unfold D
    rw [hF₀ x hx,hG₀ x hx,add_zero]
  have hD : D = 0 := by
    refine eq_zero_of_continuous_integrable_laplace_eq_zero (hFI.add hGI) (hF.add hG) hD₀ ?_
    intro u hu
    have hI := integrable_exp_neg_mul_of_integrable_nonnegative_support hFI hF.measurable hF₀ hu.le
    have hJ := integrable_exp_neg_mul_of_integrable_nonnegative_support hGI hG.measurable hG₀ hu.le
    have hT := DP.integral_exp_neg_mul_measureReal_Ioi_sub DQ hP hQ hIP hIQ hu
    have hE := DR.integral_exp_neg_mul_value hR hj hu
    have hEq : (∫ x, Real.exp (-u*x)*G x) = c*u^j*(∫ x, Real.exp (-u*x) ∂R) := by
      simp_rw [G,mul_left_comm _ c,integral_const_mul,hE]
      ring
    have hA : (∫ x, Real.exp (-u*x)*D x) =
        (∫ x, Real.exp (-u*x)*F x)+(∫ x, Real.exp (-u*x)*G x) := by
      simp_rw [D,mul_add,integral_add hI hJ]
    rw [hA,hEq]
    have hZero : u*((∫ x, Real.exp (-u*x)*F x)+
        c*u^j*(∫ x, Real.exp (-u*x) ∂R)) = 0 := by
      rw [mul_add]
      change u*(∫ x, Real.exp (-u*x)*(P.real (Ioi x)-Q.real (Ioi x))) +
        u*(c*u^j*(∫ x, Real.exp (-u*x) ∂R)) = 0
      rw [hT,← neg_sub,hL u hu,pow_succ]
      ring
    exact (mul_eq_zero.mp hZero).resolve_left hu.ne'
  have h := congrFun hD t
  change P.real (Ioi t)-Q.real (Ioi t)+c*DR.value j t = 0 at h
  linarith

end RealDensityDerivativeChain

end NHBandPoisson
