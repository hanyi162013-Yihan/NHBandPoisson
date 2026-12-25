module

public import NHBandPoisson.CriticalRingEigenlineLogEdgeLaw
public import NHBandPoisson.GibbsGlobalIncrementMoment
public import NHBandPoisson.QuadraticRingIncrementExponentialMoment

/-! The scaled logarithmic edges of the original conditional
eigenline law have uniform moments of every fixed order. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem integrable_and_integral_abs_scaledLogIncrement_pow_quadraticRing_le
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (hW : 0 < W) (k : ℕ) (j : Fin (k+1)) (p : ℕ) :
    let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
    let F (y : RingIncrements (k+1)) := |ringScaledLogIncrementCoordinate W j y|^p
    Integrable F Q ∧ (∫ y, F y ∂Q) ≤ (p.factorial:ℝ)*(2*Real.exp (1/(2*(2*δ/9)))) := by
  intro Q F
  let X (y : RingIncrements (k+1)) := |ringScaledLogIncrementCoordinate W j y|
  have hX : Measurable X := continuous_abs.measurable.comp (measurable_ringScaledLogIncrementCoordinate W j)
  have h := lintegral_pow_le_factorial_mul_lintegral_exp Q
    (show Measurable X from hX) (fun _ ↦ abs_nonneg _) p
  have hE := lintegral_exp_abs_quadraticRingGaussianIncrementLaw_le hq hδ hδ' hBulk hW k j
  have hZ (y : RingIncrements (k+1)) : X y = Real.sqrt W*|y.val j| := by
    unfold X ringScaledLogIncrementCoordinate
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [hZ] at h
  have hB := h.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hB
  have hb : (∫⁻ y, ENNReal.ofReal (F y) ∂Q) ≤
      ENNReal.ofReal ((p.factorial:ℝ)*(2*Real.exp (1/(2*(2*δ/9))))) := by
    change (∫⁻ y, ENNReal.ofReal ((X y)^p) ∂Q) ≤ _
    simp_rw [hZ]
    exact hB
  have h₀ : ∀ᵐ y ∂Q, 0 ≤ F y := ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) _
  have hI : Integrable F Q := ⟨(hX.pow_const _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI h₀] at hb
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb⟩

set_option maxHeartbeats 5500000 in
theorem exists_rightEigenline_outerLogMoment_le {A : ℝ} (hA : 0 < A) :
    ∃ D ≥ (0:ℝ), ∀ (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ), ‖z‖ ≤ 1 →
      (384:ℝ)^2 ≤ ((m+2:ℕ):ℝ) → ((k+1:ℕ):ℝ)/((m+2:ℕ):ℝ) ≤ A →
      ∀ (j : Fin (k+1)) (p : ℕ),
        let W : ℝ := (m+2:ℕ)
        let P := (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1)))
        let X (y : RingIncrements (k+1)) := |ringScaledLogIncrementCoordinate W j y|
        Integrable (fun y ↦ (X y)^p) P ∧
          (∫ y in {y | W^3 < X y}, (X y)^p ∂P) ≤ (p.factorial:ℝ)*W^p*Real.exp (D*W^2-W^3/16) := by
  obtain ⟨D,hD,hBound⟩ := exists_pinnedRingGibbs_tail_scaledIncrement_pow_of_bounded_ratio hA
  refine ⟨D,hD,?_⟩
  intro m k hk z hz hLarge hRatio j p W P X
  let q := ‖z‖^2
  let M := 44+24*Real.sqrt (3*W)*‖z‖
  let H (y : RingIncrements (k+1)) := Real.log (ringJacobianPrefactor m k z y).toReal
  have hq : 0 ≤ q := sq_nonneg _
  have hq' : q ≤ 1 := by simpa only [q,one_pow] using pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hW : 16 ≤ W := (by norm_num : (16:ℝ) ≤ (384:ℝ)^2).trans hLarge
  have hW₀ : 0 < W := (by norm_num : (0:ℝ) < 16).trans_le hW
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMW : M ≤ W/4 := by
    have hS : 384 ≤ Real.sqrt W := Real.le_sqrt_of_sq_le (show (384:ℝ)^2 ≤ W from hLarge)
    have hS₁ : Real.sqrt 3 ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      norm_num
    have hSQ := Real.sq_sqrt hW₀.le
    have hProd := mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg W)
    have h₁ := mul_le_mul_of_nonneg_right hS₁ (Real.sqrt_nonneg W)
    have h₂ := mul_le_of_le_one_right (show 0 ≤ 24*Real.sqrt (3*W) by positivity) hz
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at h₂
    have h₃ : (44:ℝ) ≤ W/8 := by linarith only [hLarge]
    unfold M
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith only [hSQ,hProd,h₁,h₂,h₃]
  have hH : Measurable H := Real.measurable_log.comp
    (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor _ _ _))
  have hLip := log_ringJacobianPrefactor_sub_le_of_sqrtEnergy m k (by omega) z hz
  have hGibbs := ringProfileWeight_eq_gibbsWeight_jacobian m k (by omega) z hz
  have hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞ := by
    unfold W H q
    simpa only [← hGibbs] using ringProfileWeight_lintegral_ne_top m k hk z
  have hLaw : rightEigenlineIncrementLaw m k hk z = pinnedRingGibbsProbabilityLaw k q W H hFin := by
    rw [rightEigenlineIncrementLaw_eq_profile _ _ hk _ hz,
      pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy _ _ hk _ hz _ hH hGibbs hFin]
  change Integrable (fun y ↦ (X y)^p)
      (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1))) ∧ _
  have hP : P = (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1))) :=
    congrArg ProbabilityMeasure.toMeasure hLaw
  rw [hLaw,hP]
  exact hBound k hq hq' hW hM hMW hRatio hH hLip hFin j p

set_option maxHeartbeats 9300000 in
theorem exists_eventually_integral_abs_scaledLogIncrement_pow_rightEigenline_le
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B) (p : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ j : Fin (k n+1),
      let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
      let F (y : RingIncrements (k n+1)) := |ringScaledLogIncrementCoordinate ((m n+2:ℕ):ℝ) j y|^p
      Integrable F P ∧ (∫ y, F y ∂P) ≤ C := by
  obtain ⟨D,hD,hTail⟩ := exists_rightEigenline_outerLogMoment_le hA
  obtain ⟨K,hK,d,hd,hCmp⟩ := exists_eventually_integral_rightEigenline_le_for_polynomial_tests
    m k z hk hz hWidth hBulk hA.le hB hRatio hEnergy (3*p)
  let B₀ := ((p*2).factorial:ℝ)*(2*Real.exp (1/(2*(2*(1/2:ℝ)/9))))
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  refine ⟨2+K*Real.sqrt B₀,by positivity,?_⟩
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  have hLim : Tendsto (fun n ↦ (p.factorial:ℝ)*(W n)^p*Real.exp (-(W n))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp hWidth).const_mul (p.factorial:ℝ)
    simpa only [Function.comp_def,mul_zero,mul_assoc,W] using h
  filter_upwards [hCmp,hd.eventually (Iio_mem_nhds zero_lt_one),hBulk,hRatio,
    hWidth.eventually_ge_atTop (max ((384:ℝ)^2) (32*D)),
    hLim.eventually (Iio_mem_nhds zero_lt_one)] with n hCmp' hd' hBulk' hRatio' hLarge hLim' j P F
  let X (y : RingIncrements (k n+1)) := |ringScaledLogIncrementCoordinate (W n) j y|
  let U : Set (RingIncrements (k n+1)) := {y | X y ≤ (W n)^3}
  let G := U.indicator F
  let Q := (quadraticRingGaussianIncrementLaw (‖z n‖^2) (W n) (k n) :
    Measure (RingIncrements (k n+1)))
  have hW : 0 < W n := by dsimp [W]; positivity
  have hW₁ : 16 ≤ W n := (by norm_num : (16:ℝ) ≤ (384:ℝ)^2).trans ((le_max_left _ _).trans hLarge)
  have hD' : 32*D ≤ W n := (le_max_right _ _).trans hLarge
  have hX : Measurable X := continuous_abs.measurable.comp (measurable_ringScaledLogIncrementCoordinate _ _)
  have hF : Measurable F := hX.pow_const _
  have hU : MeasurableSet U := measurableSet_le hX measurable_const
  have hG : Measurable G := hF.indicator hU
  have hG₀ (y : RingIncrements (k n+1)) : 0 ≤ G y :=
    indicator_nonneg (s := U) (f := F) (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) y
  have hGB (y : RingIncrements (k n+1)) : |G y| ≤ (W n)^(3*p) := by
    rw [abs_of_nonneg (hG₀ y),pow_mul]
    by_cases hy : y ∈ U
    · rw [show G y = F y from indicator_of_mem hy _]
      exact pow_le_pow_left₀ (abs_nonneg _) hy p
    · rw [show G y = 0 from indicator_of_notMem hy _]
      positivity
  have hOuter := hTail (m n) (k n) (hk n) (z n) (hz n) ((le_max_left _ _).trans hLarge) hRatio' j p
  have hTail1 : (∫ y in Uᶜ, F y ∂P) ≤ 1 := by
    have hs : D*(W n)^2 ≤ (W n)^3/32 := by
      have h := mul_le_mul_of_nonneg_right hD' (sq_nonneg (W n))
      nlinarith only [h]
    have hbig : W n ≤ (W n)^3/32 := by
      have h₁ := mul_le_mul_of_nonneg_right hW₁ hW.le
      have h₂ := mul_le_mul_of_nonneg_right (show 32 ≤ (W n)^2 by nlinarith only [h₁,hW₁]) hW.le
      nlinarith only [h₂]
    have hb : D*(W n)^2-(W n)^3/16 ≤ -(W n) := by linarith only [hs,hbig]
    have hQ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb)
      (show 0 ≤ (p.factorial:ℝ)*(W n)^p by positivity)
    have he : Uᶜ = {y | (W n)^3 < X y} := by ext y; simp [U,not_le]
    rw [he]
    exact hOuter.2.trans (hQ.trans hLim'.le)
  have hRef := integrable_and_integral_abs_scaledLogIncrement_pow_quadraticRing_le (sq_nonneg (‖z n‖))
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) hBulk' hW (k n) j (p*2)
  have hRQ : (∫ y, (G y)^2 ∂Q) ≤ B₀ := by
    have hGI : Integrable (fun y ↦ (G y)^2) Q := by
      apply integrable_of_measurable_abs_le (M := ((W n)^(3*p))^2) (hG.pow_const 2)
      intro y
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hGB y) 2
    apply (integral_mono hGI hRef.1 fun y ↦ ?_).trans hRef.2
    by_cases hy : y ∈ U
    · rw [show G y = F y from indicator_of_mem hy _]
      exact (pow_mul (X y) _ _).symm.le
    · rw [show G y = 0 from indicator_of_notMem hy _,zero_pow (by decide)]
      exact pow_nonneg (abs_nonneg _) _
  have hMain := hCmp' G hG hGB
  change |∫ y, G y ∂P| ≤ d n+K*Real.sqrt (∫ y, (G y)^2 ∂Q) at hMain
  have hSum : (∫ y, F y ∂P) = (∫ y, G y ∂P)+(∫ y in Uᶜ, F y ∂P) := by
    rw [integral_indicator hU,integral_add_compl hU hOuter.1]
  refine ⟨hOuter.1,?_⟩
  rw [hSum]
  have hBound := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRQ) hK.le
  have hB := (le_abs_self (∫ y, G y ∂P)).trans hMain
  linarith only [hBound,hTail1,hB,show d n < 1 from hd']

end NHBandPoisson
