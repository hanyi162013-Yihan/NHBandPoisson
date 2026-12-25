module

public import NHBandPoisson.PinnedRingGibbsPolynomialTests
public import NHBandPoisson.RingEigenlineBoundedWidthTightness

/-! Polynomially bounded observables of actual eigenlines can be
compared to the corresponding quadratic-ring observables. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 7500000 in
theorem exists_eventually_integral_rightEigenline_le_for_polynomial_tests_with_rate
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hE : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B) (p : ℕ) :
    ∃ K > (0:ℝ), ∃ D ≥ (0:ℝ),
      ∀ᶠ n in atTop,
        let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
          Measure (RingIncrements (k n+1)))
        let Q := (quadraticRingGaussianIncrementLaw (‖z n‖^2) ((m n+2:ℕ):ℝ) (k n) :
          Measure (RingIncrements (k n+1)))
        ∀ ψ : RingIncrements (k n+1) → ℝ, Measurable ψ → (∀ y, |ψ y| ≤ (((m n+2:ℕ):ℝ))^p) →
          |∫ y, ψ y ∂P| ≤ D*(((m n+2:ℕ):ℝ))⁻¹+K*Real.sqrt (∫ y, ψ y^2 ∂Q) := by
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let M (n : ℕ) : ℝ := (k n+1:ℕ)
  let q (n : ℕ) := ‖z n‖^2
  let L (n : ℕ) := 44+24*Real.sqrt (3*W n)*‖z n‖
  let H (n : ℕ) (y : RingIncrements (k n+1)) :=
    Real.log (ringJacobianPrefactor (m n) (k n) (z n) y).toReal
  have hW (n : ℕ) : 0 < W n := by unfold W; positivity
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hM (n : ℕ) : 0 ≤ M n := Nat.cast_nonneg _
  have hL (n : ℕ) : 0 ≤ L n := by unfold L; positivity
  let D := 2*(44:ℝ)^2*A+6*(24:ℝ)^2*B
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hSlope : ∀ᶠ n in atTop, M n*L n^2/W n ≤ D := by
    filter_upwards [hS,hE] with n hs he
    let a := (44:ℝ)
    let b := 24*Real.sqrt (3*W n)*‖z n‖
    have hP : L n^2 ≤ 2*(a^2+b^2) := by
      change (a+b)^2 ≤ _
      nlinarith only [sq_nonneg (a-b)]
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (hM n)) (hW n).le
    have heq : M n*(2*(a^2+b^2))/W n = 2*(44:ℝ)^2*(M n/W n)+6*(24:ℝ)^2*(M n*q n) := by
      unfold a b
      rw [mul_pow ((24:ℝ)*_) _ 2,mul_pow (24:ℝ) _ 2,
        Real.sq_sqrt (by positivity : 0 ≤ 3*W n)]
      change _ = 2*(44:ℝ)^2*(M n/W n)+6*(24:ℝ)^2*(M n*‖z n‖^2)
      field_simp [(hW n).ne']
      ring
    rw [heq] at h
    refine h.trans ?_
    dsimp [D]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
      (mul_le_mul_of_nonneg_left he (by norm_num))
  have hH (n : ℕ) : Measurable (H n) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor _ _ _))
  have hLip (n : ℕ) := log_ringJacobianPrefactor_sub_le_of_sqrtEnergy (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hGibbs (n : ℕ) := ringProfileWeight_eq_gibbsWeight_jacobian (m n) (k n)
    (by have := hk n; omega) (z n) (hz n)
  have hFin (n : ℕ) : (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞ := by
    unfold W H q
    simpa only [← hGibbs n] using ringProfileWeight_lintegral_ne_top (m n) (k n) (hk n) (z n)
  have hLaw (n : ℕ) : rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) =
      pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) := by
    rw [rightEigenlineIncrementLaw_eq_profile _ _ (hk n) _ (hz n),
      pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy _ _ (hk n) _ (hz n) (q n)
        (hH n) (hGibbs n) (hFin n)]
  obtain ⟨K,hK,D,hD₀,hCmp⟩ := exists_eventually_integral_pinnedRingGibbs_le_for_polynomial_tests_with_rate
    q hq (by norm_num : (0:ℝ) < 1/2) (by norm_num) hBulk k (fun n ↦ by have := hk n; omega)
    W L hW hL hWidth H hH hLip hFin hA hD hS hSlope p
  refine ⟨K,hK,D,hD₀,?_⟩
  filter_upwards [hCmp] with n hn
  dsimp only
  rw [hLaw]
  exact hn

theorem exists_eventually_integral_rightEigenline_le_for_polynomial_tests
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hE : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B) (p : ℕ) :
    ∃ K > (0:ℝ), ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
          Measure (RingIncrements (k n+1)))
        let Q := (quadraticRingGaussianIncrementLaw (‖z n‖^2) ((m n+2:ℕ):ℝ) (k n) :
          Measure (RingIncrements (k n+1)))
        ∀ ψ : RingIncrements (k n+1) → ℝ, Measurable ψ → (∀ y, |ψ y| ≤ (((m n+2:ℕ):ℝ))^p) →
          |∫ y, ψ y ∂P| ≤ d n+K*Real.sqrt (∫ y, ψ y^2 ∂Q) := by
  obtain ⟨K,hK,D,_,h⟩ := exists_eventually_integral_rightEigenline_le_for_polynomial_tests_with_rate
    m k z hk hz hWidth hBulk hA hB hS hE p
  refine ⟨K,hK,fun n ↦ D*(((m n+2:ℕ):ℝ))⁻¹,?_,h⟩
  simpa only [Function.comp_def,mul_zero] using (tendsto_inv_atTop_zero.comp hWidth).const_mul D

end NHBandPoisson
