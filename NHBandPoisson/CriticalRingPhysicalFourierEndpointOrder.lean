module

public import NHBandPoisson.CriticalRingPhysicalMassIncrementLower
public import NHBandPoisson.FourierEndpointLogLower

/-! At positive critical aspect ratio the finite physical spectra
have logarithmic absolute-frequency-weighted energy in calibrated origin disks. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace NHBandPoisson

theorem exists_eventually_ringWindowExpectedFourierFrequencyEnergy_ge_log
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
      c*Real.log ((k n+1:ℕ):ℝ) ≤ ringWindowExpectedFourierFrequencyEnergy (m n+2) (k n+1) left (U n) := by
  obtain ⟨C,hC,hInc⟩ := exists_eventually_integral_physicalRingMassIncrementSq_ge
    m k hk hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount
  refine ⟨(C/2)/(16*(1+Real.pi^2)*Real.log 2),
    by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity,?_⟩
  filter_upwards [hInc] with n hn left
  let L := k n+1
  let : NeZero L := ⟨Nat.succ_ne_zero _⟩
  let w := ringWindowExpectedSignedMassPower (m n+2) L left (U n)
  have hw (j : ℤ) : 0 ≤ w j := integral_nonneg fun x ↦ ringSignedMassPower_nonneg x j
  have hSupp (j : ℤ) (hj : j ∉ ringSignedFrequencies L) : w j = 0 := by
    simp [w,ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_right hj]
  apply tsum_ringSignedMassPower_frequency_ge_log_of_grid_increment (hk n) hw hSupp (by positivity : 0 ≤ C/2)
  intro a ha hh
  change (C/2)*blockCoordinate a ≤ ∑ j ∈ ringSignedFrequencies L,
    (1-Real.cos (2*Real.pi*(j:ℝ)*blockCoordinate a))*w j
  unfold w
  rw [sum_ringWindowExpectedSignedMassPower_one_sub_cos_eq_incrementSq left (hU n)]
  exact (show (C/2)*blockCoordinate a = (1/2)*(C*blockCoordinate a) by ring).le.trans
    (mul_le_mul_of_nonneg_left (hn left a ha hh) (by norm_num))

theorem exists_calibratedOriginRingDisks_expectedFourierFrequencyEnergy_log_order
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 < ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
        let E := ∫ p in ball 0 (r n) ×ˢ univ, ringSignedMassFrequencyEnergy (scaledPhysicalBlockMass p.2)
          ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left
        c*Real.log ((k n+1:ℕ):ℝ) ≤ E ∧ E ≤ C*(Real.log ((k n+1:ℕ):ℝ)+1) := by
  obtain ⟨r,hr,hCount,C,hC,_,hUp⟩ :=
    exists_calibratedOriginRingDisks_expectedFourierFrequencyEnergy_diverges_le_log
      m k hk hK hWidth hRatio₀ hRatio hτ hτ'
  have hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ratio+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hn ↦ hn.le
  have hLower : ∀ᶠ n in atTop, ratio/2 ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) :=
    (hRatio.eventually (Ioi_mem_nhds (by linarith only [hRatio₀]))).mono fun _ hn ↦ hn.le
  have hW (n : ℕ) : 0 < m n+2 := by omega
  have hr₁ (n : ℕ) : r n ≤ 1 :=
    radius_le_one_of_le_two_div_sqrt_size ((hk n).trans (Nat.le_mul_of_pos_left _ (hW n))) (hr n).2
  have hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*r n^2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hWidth).const_mul (4:ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h
    exact (length_mul_sq_le_of_le_two_div_sqrt_size (hW n) (Nat.succ_pos _) (hr n).1 (hr n).2).trans_eq
      (by simp only [Function.comp_apply,div_eq_mul_inv])
  obtain ⟨c,hc,hLo⟩ := exists_eventually_ringWindowExpectedFourierFrequencyEnergy_ge_log
    m k hk hWidth (by positivity : 0 < ratio/2) (by positivity : 0 < ratio+1) hLower hUpper
    r (fun n ↦ (hr n).1) hr₁ hRadius (fun n ↦ ball 0 (r n))
    (fun _ ↦ measurableSet_ball) (fun _ _ hz ↦ (mem_ball_zero_iff.mp hz).le)
    (hCount.mono fun _ h ↦ h.2.symm ▸ hτ)
  refine ⟨r,hr,hCount,τ*c,mul_pos hτ hc,C,hC,?_⟩
  filter_upwards [hLo,hUp,hCount] with n hl hu hn left E
  refine ⟨?_,hu left⟩
  dsimp only [E]
  rw [integral_ringSignedMassFrequencyEnergy_eq_mass_mul left measurableSet_ball,hn.2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl left) hτ.le

end NHBandPoisson
