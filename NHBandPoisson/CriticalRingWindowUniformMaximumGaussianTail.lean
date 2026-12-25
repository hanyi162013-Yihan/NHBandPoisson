module

public import NHBandPoisson.CriticalRingUniformMaximumGaussianTail
public import NHBandPoisson.CriticalRingWindowMaximumGaussianTail

/-! The width-uniform logarithmic Gaussian bound transfers to the probability of
seeing any high scaled block maximum in a calibrated origin disk. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem exists_eventually_uniform_rightPointwiseEigenlineKernel_critical_maximum_widthUniformGaussianTail
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B) :
    ∃ x₀ ≥ (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      ∀ z : ℂ, ‖z‖ ≤ r n → ∀ x ≥ x₀,
        rightPointwiseEigenlineKernel (m n+1) (k n) z
          (criticalBlockMaximumAtMost (k n) (Real.exp (2*Real.sqrt A*x)))ᶜ ≤
          ENNReal.ofReal (C * Real.exp (-(1/1152:ℝ)*x^2)) := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp
    (eventually_measureReal_quadraticRingInterpolatedPath_norm_gt_le_exp
      (by norm_num : (0:ℝ) < 1/2) (by norm_num))
  let x₀ := max s 0
  have hx₀ : 0 ≤ x₀ := le_max_right _ _
  refine ⟨x₀,hx₀,?_⟩
  let S (n : ℕ) : Set (ℂ × ℝ) := {v | ‖v.1‖ ≤ r n ∧ x₀ ≤ v.2}
  let a (x : ℝ) := Real.exp (-(1/1152:ℝ)*x^2)
  let F (n : ℕ) (v : ℂ × ℝ) :=
    (rightPointwiseEigenlineKernel (m n+1) (k n) v.1).real
      (criticalBlockMaximumAtMost (k n) (Real.exp (2*Real.sqrt A*v.2)))ᶜ / a v.2
  have ha (x : ℝ) : 0 < a x := Real.exp_pos _
  have hS (n : ℕ) : (S n).Nonempty := ⟨(0,x₀),by simp [S,hr n]⟩
  have hAll (f : ℕ → ℂ × ℝ) (hf : ∀ n, f n ∈ S n) :
      ∃ C : ℝ, ∀ᶠ n in atTop, F n (f n) ≤ C := by
    let z (n : ℕ) := (f n).1
    have hz (n : ℕ) : ‖z n‖ ≤ 1 := ((hf n).1 : ‖z n‖ ≤ r n).trans (hr' n)
    have hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B := by
      filter_upwards [hRadius] with n hn
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf n).1 2)
        (by positivity)).trans hn
    have hℓ : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK)
    have hBulk : ∀ᶠ n in atTop, ‖z n‖^2 ≤ 1-(1/2:ℝ) := by
      filter_upwards [hEnergy,hℓ.eventually_ge_atTop (2*B)] with n hn hℓn
      have h : (0:ℝ) < (k n+1:ℕ) := by positivity
      have hq : ‖z n‖^2 ≤ B/((k n+1:ℕ):ℝ) := (le_div_iff₀ h).mpr (by simpa only [mul_comm] using hn)
      exact hq.trans ((div_le_iff₀ h).mpr (by linarith))
    obtain ⟨C,_,h⟩ := exists_eventually_rightPointwiseEigenlineKernel_critical_maximum_widthUniformGaussianTail
      m k z hk hz hWidth hBulk hA hB hRatio hEnergy hx₀
      (fun x hx q W hq hb hw ℓ hℓ ↦ by
        have h := hs x ((le_max_left s 0).trans hx) hq hb hw hℓ
        norm_num at h ⊢
        exact h)
    refine ⟨C,h.mono fun n hn ↦ (div_le_iff₀ (ha (f n).2)).mpr ?_⟩
    exact hn (f n).2 (hf n).2
  obtain ⟨C,hC⟩ := exists_eventually_forall_mem_le_of_along_selections S hS F hAll
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  filter_upwards [hC] with n hn z hz x hx
  let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
  let E := (criticalBlockMaximumAtMost (W := m n+2) (k n) (Real.exp (2*Real.sqrt A*x)))ᶜ
  let : IsMarkovKernel (rightPointwiseEigenlineKernel (m n+1) (k n)) :=
    isMarkovKernel_rightPointwiseEigenlineKernel _ _ (hk n)
  have h := hn (z,x) ⟨hz,hx⟩
  change κ.real E / a x ≤ C at h
  change κ E ≤ ENNReal.ofReal (max C 1*a x)
  rw [← ENNReal.ofReal_toReal (measure_ne_top κ E)]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (ha x)).mp (h.trans (le_max_left _ _)))

theorem exists_calibratedOriginRingDisks_critical_blockMaximum_widthUniformGaussianTail
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∃ x₀ ≥ (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ≥ x₀,
        (matrixLaw (m n+2) (k n+1)).real (eigenlineWindowFailures (ball 0 (r n))
          (criticalBlockMaximumAtMost (k n) (Real.exp (2*Real.sqrt A*x)))) ≤
          2*C*τ * Real.exp (-(1/1152:ℝ)*x^2) := by
  obtain ⟨r,hr,hCount⟩ := exists_calibratedOriginRingDisks m k hk hWidth hRatio hτ hτ'
  refine ⟨r,hr,hCount,?_⟩
  have hW (n : ℕ) : 0 < m n+2 := by omega
  have hR₁ (n : ℕ) : r n ≤ 1 :=
    radius_le_one_of_le_two_div_sqrt_size ((hk n).trans (Nat.le_mul_of_pos_left _ (hW n))) (hr n).2
  have hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*r n^2 ≤ 1 := by
    filter_upwards [hWidth.eventually_ge_atTop (4:ℝ)] with n hn
    exact (length_mul_sq_le_of_le_two_div_sqrt_size (hW n) (Nat.succ_pos _) (hr n).1 (hr n).2).trans
      ((div_le_one (Nat.cast_pos.mpr (hW n))).mpr hn)
  obtain ⟨x₀,hx₀,C,hC,hCond⟩ := exists_eventually_uniform_rightPointwiseEigenlineKernel_critical_maximum_widthUniformGaussianTail
    m k hk hK hWidth hA zero_le_one hRatio r (fun n ↦ (hr n).1) hR₁ hRadius
  refine ⟨x₀,hx₀,C,hC,?_⟩
  filter_upwards [hCond,hCount] with n hn hCn x hx
  let U := ball (0:ℂ) (r n)
  let S := criticalBlockMaximumAtMost (W := m n+2) (k n) (Real.exp (2*Real.sqrt A*x))
  let M := matrixLaw (m n+2) (k n+1)
  let ε := C * Real.exp (-(1/1152:ℝ)*x^2)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hS : MeasurableSet S := measurableSet_criticalBlockMaximumAtMost _ _ _
  have hPair := count_measure_prod_critical_maximum_gaussianTail (hk n)
    (show MeasurableSet U from measurableSet_ball) hS
    (fun z hz ↦ (mem_ball_zero_iff.mp hz).le) (fun z hz ↦ hn z hz x hx)
  have hWindow : (fun w : ℂ ↦ (↑(1 : ℝ) : ℂ) * (w - 0)) ⁻¹' U = U := by ext w; simp
  have hUpper := measureReal_eigenlineWindowFailures_le M 1 0 (B := U) measurableSet_ball hS hε
    (by simpa only [hWindow,indexedEigenpairCountingMeasure,M,rightEigenpairCountingMeasure] using hPair.1)
    (by simpa only [hWindow,indexedEigenpairCountingMeasure,M,leftEigenpairCountingMeasure] using hPair.2)
  rw [hWindow,← expectedSpectrum_real_eq_integral_scaledBandWindowCount _
    (show MeasurableSet U from measurableSet_ball)] at hUpper
  change _ ≤ 2*ε*(expectedSpectrum M).real (ball 0 (r n)) at hUpper
  rw [hCn.2] at hUpper
  exact hUpper.trans_eq (by dsimp [ε]; ring)

end NHBandPoisson
