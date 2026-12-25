module

public import NHBandPoisson.CriticalRingProjectorMomentBounds
public import NHBandPoisson.CountDisintegrationObservableComparison
public import NHBandPoisson.SubcriticalRingCalibratedDisk

/-! Critical expected eigenpair mixed moments are bounded by a
constant times the expected spectral count, uniformly over subwindows. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Topology

namespace NHBandPoisson

theorem integrable_and_integral_countingMeasure_le_of_pointwise_nonnegative
    {m k : ℕ} (hk : 4 ≤ k+1) {U : Set ℂ} (hU : MeasurableSet U) {r : ℝ}
    (hSub : ∀ z ∈ U, ‖z‖ ≤ r) {G : BandMatrix (m+2) (k+1) → ℝ} (hG : Measurable G)
    {C : ℝ} (hC : 0 ≤ C)
    (hn : ∀ z : ℂ, ‖z‖ ≤ r →
      let κ := rightPointwiseEigenlineKernel (m+1) k z
      (0 ≤ᵐ[κ] G) ∧ Integrable G κ ∧ (∫ P, G P ∂κ) ≤ C) :
    let D := U ×ˢ (univ : Set (BandMatrix (m+2) (k+1)))
    let μ := rightEigenpairCountingMeasure (m+2) (k+1)
    let ν := leftEigenpairCountingMeasure (m+2) (k+1)
    (IntegrableOn (G ∘ Prod.snd) D μ ∧ (∫ p in D, G p.2 ∂μ) ≤ C*μ.real D) ∧
      (IntegrableOn (G ∘ Prod.snd) D ν ∧ (∫ p in D, G p.2 ∂ν) ≤ C*ν.real D) := by
  let μ := rightEigenpairCountingMeasure (m+2) (k+1)
  let ν := leftEigenpairCountingMeasure (m+2) (k+1)
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [rightEigenpairCountingMeasure_univ]
    exact ENNReal.natCast_lt_top _⟩
  let : IsFiniteMeasure ν := by
    unfold ν
    rw [leftEigenpairCountingMeasure_eq_map]
    change IsFiniteMeasure (μ.map conjugateSpectralMark)
    infer_instance
  let : IsMarkovKernel (rightPointwiseEigenlineKernel (m+1) k) :=
    isMarkovKernel_rightPointwiseEigenlineKernel _ _ hk
  let : IsMarkovKernel (leftPointwiseEigenlineKernel (m+1) k) :=
    isMarkovKernel_leftPointwiseEigenlineKernel _ _ hk
  have hD := (measurable_const (a := pinnedChartMassConstantWidth (m+1) k)).mul
    (measurable_pinnedProfilePartition (m+1) k)
  have hCond (z : ℂ) (hz : z ∈ U) :
      let κ := rightPointwiseEigenlineKernel (m+1) k z
      (0 ≤ᵐ[κ] G) ∧ Integrable G κ ∧ |(∫ P, G P ∂κ)-(0:ℝ)| ≤ C := by
    obtain ⟨h₀,hInt,hUp⟩ := hn z (hSub z hz)
    exact ⟨h₀,hInt,by rwa [sub_zero,abs_of_nonneg (integral_nonneg_of_ae h₀)]⟩
  obtain ⟨hIR,hR⟩ := integral_and_abs_sub_mass_mul_le_of_kernel_integral (g := id) measurable_id hD
    (lintegral_countingMeasure_rightPointwiseEigenlineKernel _ _ hk) hU hG (le_refl 0) hC hCond
  obtain ⟨hIL,hL⟩ := integral_and_abs_sub_mass_mul_le_of_kernel_integral (g := Complex.conjCLE)
    Complex.conjCLE.continuous.measurable hD
    (lintegral_countingMeasure_leftPointwiseEigenlineKernel _ _ hk) hU hG (le_refl 0) hC
    (fun z hz ↦ by
      rw [leftPointwiseEigenlineKernel,Kernel.comap_apply]
      obtain ⟨h₀,hInt,hUp⟩ := hn (Complex.conjCLE z) (by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hSub z hz)
      exact ⟨h₀,hInt,by rwa [sub_zero,abs_of_nonneg (integral_nonneg_of_ae h₀)]⟩)
  exact ⟨⟨hIR,(le_abs_self _).trans (by simpa only [zero_mul,sub_zero] using hR)⟩,
    ⟨hIL,(le_abs_self _).trans (by simpa only [zero_mul,sub_zero] using hL)⟩⟩

theorem exists_eventually_countingMeasure_critical_jointMoment_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B) (a b c : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ U : Set ℂ, MeasurableSet U → (∀ z ∈ U, ‖z‖ ≤ r n) →
      let D := U ×ˢ (univ : Set (BandMatrix (m n+2) (k n+1)))
      let G := markedRingBlockMassJointMomentReadout (k n) a b c
      let μ := rightEigenpairCountingMeasure (m n+2) (k n+1)
      let ν := leftEigenpairCountingMeasure (m n+2) (k n+1)
      (IntegrableOn (G ∘ Prod.snd) D μ ∧ (∫ p in D, G p.2 ∂μ) ≤ C*μ.real D) ∧
        (IntegrableOn (G ∘ Prod.snd) D ν ∧ (∫ p in D, G p.2 ∂ν) ≤ C*ν.real D) := by
  obtain ⟨C,hC,h⟩ := exists_eventually_uniform_rightPointwiseEigenlineKernel_critical_jointMoment_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius a b c
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn U hU hSub
  exact integrable_and_integral_countingMeasure_le_of_pointwise_nonnegative (hk n) hU hSub
    (measurable_markedRingBlockMassJointMomentReadout _ _ _ _ _) hC.le hn

theorem exists_calibratedOriginRingDisks_critical_jointMoment_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∀ a b c : ℕ, ∃ C > (0:ℝ), ∀ᶠ n in atTop,
        let D := ball (0:ℂ) (r n) ×ˢ (univ : Set (BandMatrix (m n+2) (k n+1)))
        let G := markedRingBlockMassJointMomentReadout (k n) a b c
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
  intro a b c
  obtain ⟨C,hC,hWin⟩ := exists_eventually_countingMeasure_critical_jointMoment_le
    m k hk hK hWidth hA zero_le_one hRatio r (fun n ↦ (hr n).1) hR₁ hRadius a b c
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
