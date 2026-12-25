module

public import NHBandPoisson.CriticalRingWindowUniformMaximumGaussianTail
public import NHBandPoisson.GaussianTailSquareMoment

/-! The scaled block maximum has a bounded exponential moment of its
squared positive logarithm in the finite critical ensemble. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Topology

namespace NHBandPoisson

def normalizedBlockMaximumLog (A t : ℝ) : ℝ := Real.log (max 1 t)/(2*Real.sqrt A)

theorem continuous_normalizedBlockMaximumLog (A : ℝ) :
    Continuous (normalizedBlockMaximumLog A) := by
  apply Continuous.div_const
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  apply (Real.continuousAt_log (ne_of_gt (zero_lt_one.trans_le (le_max_left (1:ℝ) t)))).comp
  exact (continuous_const.max continuous_id).continuousAt

theorem normalizedBlockMaximumLog_nonneg (A t : ℝ) :
    0 ≤ normalizedBlockMaximumLog A t :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem lt_normalizedBlockMaximumLog_iff {A x t : ℝ} (hA : 0 < A) (hx : 0 ≤ x) :
    x < normalizedBlockMaximumLog A t ↔ Real.exp (2*Real.sqrt A*x) < t := by
  have ha : 0 < 2*Real.sqrt A := by positivity
  have he : 1 ≤ Real.exp (2*Real.sqrt A*x) := Real.one_le_exp_iff.mpr (by positivity)
  unfold normalizedBlockMaximumLog
  rw [lt_div_iff₀ ha,mul_comm x,← Real.exp_lt_exp,Real.exp_log
    (zero_lt_one.trans_le (le_max_left _ _)),lt_max_iff]
  exact or_iff_right (not_lt_of_ge he)

def criticalBlockMaximumSquareLogMoment {W : ℕ} (k : ℕ) (A : ℝ) (P : BandMatrix W (k+1)) : ℝ :=
  Real.exp ((1/2304:ℝ)*(normalizedBlockMaximumLog A ‖markedRingScaledBlockMassReadout k P‖)^2)

theorem measurable_criticalBlockMaximumSquareLogMoment (W k : ℕ) (A : ℝ) :
    Measurable (criticalBlockMaximumSquareLogMoment (W := W) k A) :=
  Real.measurable_exp.comp (((((continuous_normalizedBlockMaximumLog A).measurable.comp
    (measurable_markedRingScaledBlockMassReadout W k).norm).pow_const 2)).const_mul _)

theorem exists_eventually_uniform_rightPointwiseEigenlineKernel_critical_squareLogMoment_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
      let G := criticalBlockMaximumSquareLogMoment (k n) A
      (0 ≤ᵐ[κ] G) ∧ Integrable G κ ∧ (∫ P, G P ∂κ) ≤ C := by
  obtain ⟨x₀,hx₀,D,hD,h⟩ :=
    exists_eventually_uniform_rightPointwiseEigenlineKernel_critical_maximum_widthUniformGaussianTail
      m k hk hK hWidth hA hB hRatio r hr hr' hRadius
  obtain ⟨C,hC,hI⟩ := exists_integral_exp_sq_le_of_gaussianTail
    (C := D) (by norm_num : (0:ℝ) < 1/1152) hx₀
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn z hz
  let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
  let X (P : BandMatrix (m n+2) (k n+1)) :=
    normalizedBlockMaximumLog A ‖markedRingScaledBlockMassReadout (k n) P‖
  let : IsMarkovKernel (rightPointwiseEigenlineKernel (m n+1) (k n)) :=
    isMarkovKernel_rightPointwiseEigenlineKernel _ _ (hk n)
  have hX : Measurable X := (continuous_normalizedBlockMaximumLog A).measurable.comp
    (measurable_markedRingScaledBlockMassReadout _ _).norm
  have hX₀ : 0 ≤ᵐ[κ] X := ae_of_all _ fun _ ↦ normalizedBlockMaximumLog_nonneg A _
  have hTail (x : ℝ) (hx : x₀ ≤ x) : κ.real {P | x < X P} ≤ D*Real.exp (-(1/1152:ℝ)*x^2) := by
    have he : {P | x < X P} =
        (criticalBlockMaximumAtMost (k n) (Real.exp (2*Real.sqrt A*x)))ᶜ := by
      ext P
      simpa only [mem_ofPred_eq,mem_compl_iff,criticalBlockMaximumAtMost,not_le,X] using
        (lt_normalizedBlockMaximumLog_iff (t := ‖markedRingScaledBlockMassReadout (k n) P‖) hA (hx₀.trans hx))
    rw [he,measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hn z hz x hx)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have h := hI κ hX.aemeasurable hX₀ hTail
  norm_num at h
  refine ⟨ae_of_all _ fun _ ↦ Real.exp_nonneg _,?_⟩
  exact h

theorem exists_eventually_countingMeasure_critical_squareLogMoment_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ U : Set ℂ, MeasurableSet U → (∀ z ∈ U, ‖z‖ ≤ r n) →
      let D := U ×ˢ (univ : Set (BandMatrix (m n+2) (k n+1)))
      let G := criticalBlockMaximumSquareLogMoment (k n) A
      let μ := rightEigenpairCountingMeasure (m n+2) (k n+1)
      let ν := leftEigenpairCountingMeasure (m n+2) (k n+1)
      (IntegrableOn (G ∘ Prod.snd) D μ ∧ (∫ p in D, G p.2 ∂μ) ≤ C*μ.real D) ∧
        (IntegrableOn (G ∘ Prod.snd) D ν ∧ (∫ p in D, G p.2 ∂ν) ≤ C*ν.real D) := by
  obtain ⟨C,hC,h⟩ := exists_eventually_uniform_rightPointwiseEigenlineKernel_critical_squareLogMoment_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn U hU hSub
  exact integrable_and_integral_countingMeasure_le_of_pointwise_nonnegative (hk n) hU hSub
    (measurable_criticalBlockMaximumSquareLogMoment _ _ _) hC.le hn

theorem exists_calibratedOriginRingDisks_critical_squareLogMoment_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∃ C > (0:ℝ), ∀ᶠ n in atTop,
        let D := ball (0:ℂ) (r n) ×ˢ (univ : Set (BandMatrix (m n+2) (k n+1)))
        let G := criticalBlockMaximumSquareLogMoment (k n) A
        let μ := rightEigenpairCountingMeasure (m n+2) (k n+1)
        let ν := leftEigenpairCountingMeasure (m n+2) (k n+1)
        (IntegrableOn (G ∘ Prod.snd) D μ ∧ (∫ p in D, G p.2 ∂μ) ≤ C*τ) ∧
          (IntegrableOn (G ∘ Prod.snd) D ν ∧ (∫ p in D, G p.2 ∂ν) ≤ C*τ) := by
  obtain ⟨r,hr,hCount⟩ := exists_calibratedOriginRingDisks m k hk hWidth hRatio hτ hτ'
  refine ⟨r,hr,hCount,?_⟩
  let W (n : ℕ) := m n+2
  let ℓ (n : ℕ) := k n+1
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; omega
  have hℓ (n : ℕ) : 0 < ℓ n := Nat.succ_pos _
  have hR₁ (n : ℕ) : r n ≤ 1 :=
    radius_le_one_of_le_two_div_sqrt_size ((hk n).trans (Nat.le_mul_of_pos_left _ (hW n))) (hr n).2
  have hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*r n^2 ≤ 1 := by
    filter_upwards [hWidth.eventually_ge_atTop (4:ℝ)] with n hn
    exact (length_mul_sq_le_of_le_two_div_sqrt_size (hW n) (hℓ n) (hr n).1 (hr n).2).trans
      ((div_le_one (Nat.cast_pos.mpr (hW n))).mpr hn)
  obtain ⟨C,hC,hWin⟩ := exists_eventually_countingMeasure_critical_squareLogMoment_le
    m k hk hK hWidth hA zero_le_one hRatio r (fun n ↦ (hr n).1) hR₁ hRadius
  refine ⟨C,hC,?_⟩
  filter_upwards [hWin,hCount] with n hn hCn
  have hR : (rightEigenpairCountingMeasure (W n) (ℓ n)).real (ball (0:ℂ) (r n) ×ˢ univ) = τ := by
    change (rightEigenpairCountingMeasure (W n) (ℓ n) (ball 0 (r n) ×ˢ univ)).toReal = τ
    rw [rightEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum measurableSet_ball]
    exact hCn.2
  have hL : (leftEigenpairCountingMeasure (W n) (ℓ n)).real (ball (0:ℂ) (r n) ×ˢ univ) = τ := by
    change (leftEigenpairCountingMeasure (W n) (ℓ n) (ball 0 (r n) ×ˢ univ)).toReal = τ
    rw [leftEigenpairCountingMeasure_prod_univ_eq_expectedSpectrum measurableSet_ball]
    exact hCn.2
  have h := hn (ball 0 (r n)) measurableSet_ball (fun z hz ↦ (mem_ball_zero_iff.mp hz).le)
  dsimp only at h
  rw [hR,hL] at h
  exact h

end NHBandPoisson
