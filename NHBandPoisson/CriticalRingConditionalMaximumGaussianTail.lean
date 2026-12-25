module

public import NHBandPoisson.CriticalRingMaximumTail
public import NHBandPoisson.QuadraticRingPathGaussianTail

/-! A Gaussian bound in the logarithmic threshold, with an
inverse-width error of any fixed order. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem sqrt_quadraticRingPathGaussianTail (x : ℝ) :
    Real.sqrt (12*Real.exp (-(1/576:ℝ)*x^2)) =
      Real.sqrt 12*Real.exp (-(1/1152:ℝ)*x^2) := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]
  congr 1
  rw [← Real.exp_half]
  congr 1
  ring

theorem rightPointwiseEigenlineKernel_real_criticalBlockMaximum_eq
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (t : ℝ) :
    (rightPointwiseEigenlineKernel (m+1) k z).real (criticalBlockMaximumAtMost k t)ᶜ =
      (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1))).real
        {y | t < ‖ringScaledBlockMassReadout (k+1) ((m+2:ℕ):ℝ) y‖} := by
  let I := pinnedIncrementEquiv k ∘ markedLogMassProfile (W := m+2) (k := k)
  let E : Set (RingIncrements (k+1)) := {y | t < ‖ringScaledBlockMassReadout (k+1) ((m+2:ℕ):ℝ) y‖}
  let κ := rightPointwiseEigenlineKernel (m+1) k z
  have hI : Measurable I :=
    (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).norm.measurable
  change κ.real _ = (κ.map I).real E
  rw [map_measureReal_apply hI hE]
  have hSet : I ⁻¹' E = (criticalBlockMaximumAtMost (W := m+2) k t)ᶜ := by
    ext v
    simp [E,I,criticalBlockMaximumAtMost,markedRingScaledBlockMassReadout]
  rw [hSet]

theorem measureReal_quadraticRing_scaledMass_gt_le_pathNorm
    {q W A : ℝ} {k : ℕ} (hRatio : ((k+1:ℕ):ℝ)/W ≤ A)
    (x : ℝ) :
    (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1))).real
      {y | Real.exp (2*Real.sqrt A*x) < ‖ringScaledBlockMassReadout (k+1) W y‖} ≤
      (quadraticRingInterpolatedPathLaw q W (k+1) : Measure C(unitInterval, ℝ)).real {f | x < ‖f‖} := by
  let T := ringIncrementPathReadout (k+1) (Real.sqrt (W/((k+1:ℕ):ℝ)))
  let F : Set C(unitInterval, ℝ) := {f | x < ‖f‖}
  let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
  have hT : Measurable T := (continuous_ringIncrementPathReadout _ _).measurable
  have hF : MeasurableSet F := measurableSet_lt measurable_const continuous_norm.measurable
  have hMap : Q.map T = (quadraticRingInterpolatedPathLaw q W (k+1) : Measure C(unitInterval, ℝ)) :=
    congrArg ProbabilityMeasure.toMeasure (quadraticRingGaussianIncrementLaw_map_path q W k)
  rw [← hMap,map_measureReal_apply hT hF]
  refine measureReal_mono ?_ (measure_ne_top Q _)
  intro y hy
  have hS : ‖ringScaledBlockMassReadout (k+1) W y‖ ≤
      Real.exp (2*Real.sqrt (((k+1:ℕ):ℝ)/W)*‖T y‖) :=
    norm_ringScaledBlockMassPath_le_exp (Nat.succ_pos _) (Real.sqrt_nonneg _) (T y)
  by_contra hTy
  apply (not_le_of_gt (show Real.exp (2*Real.sqrt A*x) < ‖ringScaledBlockMassReadout (k+1) W y‖ from hy))
  refine hS.trans (Real.exp_le_exp.mpr ?_)
  have hs := Real.sqrt_le_sqrt hRatio
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) (le_of_not_gt (fun h ↦ hTy h))
    (norm_nonneg _) (by positivity)

set_option maxHeartbeats 7000000 in
theorem exists_eventually_rightPointwiseEigenlineKernel_critical_maximum_gaussianTail
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hz : ∀ n, ‖z n‖ ≤ 1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B) (p : ℕ)
    {x₀ : ℝ}
    (hRef : ∀ x ≥ x₀, ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-(1/2:ℝ) → 0 < W →
      ∀ {ℓ : ℕ}, 0 < ℓ → (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ)).real
        {f | x < ‖f‖} ≤ 12*Real.exp (-(1/576:ℝ)*x^2)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ≥ x₀,
      (rightPointwiseEigenlineKernel (m n+1) (k n) (z n)).real
        (criticalBlockMaximumAtMost (k n) (Real.exp (2*Real.sqrt A*x)))ᶜ ≤
          C * ((((m n+2:ℕ):ℝ)⁻¹)^(p+1) + Real.exp (-(1/1152:ℝ)*x^2)) := by
  obtain ⟨K,hK,D,hD,hCmp⟩ := exists_eventually_integral_rightEigenline_le_for_polynomial_tests_with_rate
    m k z hk hz hWidth hBulk hA hB hRatio hEnergy p
  refine ⟨1+D+K*Real.sqrt 12,by positivity,?_⟩
  filter_upwards [hCmp,hBulk,hRatio] with n hCn hBn hRn x hx
  let W : ℝ := (m n+2:ℕ)
  let ℓ := k n+1
  let q := ‖z n‖^2
  let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements ℓ))
  let Q := (quadraticRingGaussianIncrementLaw q W (k n) : Measure (RingIncrements ℓ))
  let S := ringScaledBlockMassReadout ℓ W
  let t := Real.exp (2*Real.sqrt A*x)
  let E : Set (RingIncrements ℓ) := {y | t < ‖S y‖}
  let w := W^p
  have hW : 0 < W := by dsimp [W]; positivity
  have hw : 0 < w := pow_pos hW _
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).norm.measurable
  have hQ : Q.real E ≤ 12*Real.exp (-(1/576:ℝ)*x^2) :=
    (measureReal_quadraticRing_scaledMass_gt_le_pathNorm (k := k n) (q := q) hRn x).trans (hRef x hx (sq_nonneg _) hBn hW (Nat.succ_pos _))
  let G := E.indicator (fun _ : RingIncrements ℓ ↦ w)
  have hG : Measurable G := measurable_const.indicator hE
  have hGB (y : RingIncrements ℓ) : |G y| ≤ w := by
    by_cases hy : y ∈ E
    · rw [show G y = w from indicator_of_mem hy _,abs_of_pos hw]
    · rw [show G y = 0 from indicator_of_notMem hy _,abs_zero]
      exact hw.le
  have hGsq : (fun y ↦ G y^2) = E.indicator (fun _ ↦ w^2) := by
    funext y
    by_cases hy : y ∈ E <;> simp [G,hy]
  have hGI : (∫ y, G y ∂P) = w*P.real E := by
    rw [show G = E.indicator (fun _ : RingIncrements ℓ ↦ w) from rfl,integral_indicator_const w hE]
    simp [smul_eq_mul,mul_comm]
  have hGJ : (∫ y, G y^2 ∂Q) = w^2*Q.real E := by
    rw [hGsq,integral_indicator_const (w^2) hE]
    simp [smul_eq_mul,mul_comm]
  have h := hCn G hG hGB
  change |∫ y, G y ∂P| ≤ D*W⁻¹+K*Real.sqrt (∫ y, G y^2 ∂Q) at h
  rw [hGI,hGJ,Real.sqrt_mul (sq_nonneg w),Real.sqrt_sq hw.le,
    abs_of_nonneg (mul_nonneg hw.le measureReal_nonneg)] at h
  have hBound : P.real E ≤ D*(W⁻¹)^(p+1)+K*Real.sqrt 12*Real.exp (-(1/1152:ℝ)*x^2) := by
    calc
      _ ≤ (D*W⁻¹+K*(w*Real.sqrt (12*Real.exp (-(1/576:ℝ)*x^2))))/w := by
        apply (le_div_iff₀ hw).mpr
        rw [mul_comm (P.real E) w]
        exact h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) hw.le) hK.le))
      _ = _ := by
        rw [sqrt_quadraticRingPathGaussianTail,pow_succ,inv_pow]
        dsimp [w]
        field_simp [hW.ne',pow_ne_zero p hW.ne']
        ring
  rw [rightPointwiseEigenlineKernel_real_criticalBlockMaximum_eq (m n) (k n) (hk n)]
  have hD' : D ≤ 1+D+K*Real.sqrt 12 := by linarith [mul_nonneg hK.le (Real.sqrt_nonneg 12)]
  have hK' : K*Real.sqrt 12 ≤ 1+D+K*Real.sqrt 12 := by linarith
  refine hBound.trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hD' (by positivity))
    (mul_le_mul_of_nonneg_right hK' (Real.exp_nonneg _))

end NHBandPoisson
