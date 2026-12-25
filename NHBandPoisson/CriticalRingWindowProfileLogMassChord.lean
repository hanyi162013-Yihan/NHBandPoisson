module

public import NHBandPoisson.CriticalRingClippedProfileLogMassChord
public import NHBandPoisson.ProfileScalarResampling
public import NHBandPoisson.RingWindowSignedKernelIntegral
public import NHBandPoisson.CriticalRingExpectedGridMoments

/-! Under near-origin eigenpair sampling, the log-mass fluctuation
over a growing arc is independent of any weak limit of the full profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)
local notation "γ" => (nearOriginRingMesoscopicGaussianProbability : Measure ℝ)

def ringWindowMassProfileLogMassChordProbability {W : ℕ} (k : ℕ) (left : Bool)
    (U : Set ℂ) (j : Fin (k+1)) : ProbabilityMeasure (Path × ℝ) :=
  (ringWindowScaledMassProbability (W := W) k left U).map
    (fun f ↦ (f,ringPathScaledLogMassChord k (W:ℝ) j f))

set_option maxHeartbeats 7000000 in
theorem eventually_integral_ringWindow_clippedProfile_logMassChord_sub_average_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val)
    (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    {H : Path × ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (hHB : ∀ p, |H p| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ left : Bool,
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure Path)
      let H' (p : Path × ℝ) := H (clipRingMassPath M p.1,p.2)
      |∫ f, profileScalarResamplingTest (ringPathScaledLogMassChord (k n) ((m n+2:ℕ):ℝ) (j n)) γ H' f ∂P| ≤ ε := by
  let H' (p : Path × ℝ) := H (clipRingMassPath M p.1,p.2)
  let G (n : ℕ) := profileScalarResamplingTest (ringPathScaledLogMassChord (k n) ((m n+2:ℕ):ℝ) (j n)) γ H'
  let F (n : ℕ) := markedRingScaledBlockMassReadout (W := m n+2) (k n)
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let V (n : ℕ) (z : ℂ) := ∫ P, G n (F n P) ∂rightPointwiseEigenlineKernel (m n+1) (k n) z
  have hS (n : ℕ) : (S n).Nonempty :=
    ⟨0,by change ‖(0:ℂ)‖ ≤ r n; simpa only [norm_zero] using hr n⟩
  have hAll (z : ℕ → ℂ) (hz : ∀ n, z n ∈ S n) : Tendsto (fun n ↦ V n (z n)) atTop (𝓝 0) := by
    have hE := tendsto_length_mul_norm_sq_of_disk (fun n ↦ show ‖z n‖ ≤ r n from hz n) hRadius
    have hq : Tendsto (fun n ↦ ‖z n‖^2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hE
      exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.succ_pos (k n))
    let x (n : ℕ) := if ‖z n‖^2 ≤ 1-(1/2:ℝ) then z n else 0
    have hx (n : ℕ) : ‖x n‖^2 ≤ 1-(1/2:ℝ) := by
      unfold x
      split_ifs with h
      · exact h
      · simp only [norm_zero]
        norm_num
    have heq : x =ᶠ[atTop] z := by
      filter_upwards [hq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1-1/2))] with n hn
      exact ite_eq_left (show ‖z n‖^2 ≤ 1-(1/2:ℝ) from hn.le)
    have hE' : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖x n‖^2) atTop (𝓝 0) := by
      apply hE.congr'
      filter_upwards [heq] with n hn
      rw [hn]
    have h := tendsto_integral_rightKernel_clippedProfile_logMassChord_sub_average_zero
      m k x hk hWidth hx hA₀ hA hLower hUpper hE' j hj hArc hRate hM hB hH hHB
    change Tendsto (fun n ↦ V n (x n)) atTop (𝓝 0) at h
    exact h.congr' (heq.mono fun n hn ↦ congrArg (V n) hn)
  have hForall := eventually_forall_mem_of_tendsto_along_selections S hS V 0 hAll
    (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hForall,hCount] with n hn hPos left P H''
  have hH' : Measurable H' := hH.continuous.measurable.comp
    ((((lipschitzWith_clipRingMassPath M).continuous.measurable).comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable (G n) := measurable_profileScalarResamplingTest (measurable_ringPathScaledLogMassChord _ _ _) γ hH'
  have hGB : ∀ f, |G n f| ≤ 2*B := abs_profileScalarResamplingTest_le _ γ (fun p ↦ hHB (clipRingMassPath M p.1,p.2))
  have hUnif (z : ℂ) (hz : ‖z‖ ≤ r n) : |V n z| ≤ ε := by
    have h := Metric.mem_ball.mp (hn z hz)
    rw [Real.dist_eq,sub_zero] at h
    exact h.le
  exact abs_integral_ringWindowMarkProbability_le_of_uniform_rightKernel (hk n) _ left
    (hU n) hPos (hSub n) (measurable_markedRingScaledBlockMassReadout _ _) hG
    (mul_nonneg (by norm_num) hB) hε.le hGB hUnif

set_option maxHeartbeats 7500000 in
theorem eventually_integral_ringWindowProfile_logMassChord_sub_average_lt
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val)
    (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B) {H : Path × ℝ → ℝ} {K : ℝ≥0}
    (hH : LipschitzWith K H) (hHB : ∀ p, |H p| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ left : Bool,
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure Path)
      |∫ f, profileScalarResamplingTest (ringPathScaledLogMassChord (k n) ((m n+2:ℕ):ℝ) (j n)) γ H f ∂P| < ε := by
  have hR := (hRadius.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨C,hC,hMom⟩ := exists_eventually_integral_ringWindowGridJointMoment_le
    m k hk hK hWidth hA zero_le_one hUpper r hr hr' hR U hU hSub hCount 2 0 0
  have hPow : Tendsto (fun x : ℝ ↦ x^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hLim : Tendsto (fun x : ℝ ↦ (4*B/x^2)*C) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp hPow).const_mul (4*B)).mul_const C
    simpa only [mul_zero,zero_mul,div_eq_mul_inv,Function.comp_def] using h
  obtain ⟨M,hM,hSmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hLim.eventually (Iio_mem_nhds (by positivity : 0 < ε/2)))).exists
  have hClip := eventually_integral_ringWindow_clippedProfile_logMassChord_sub_average_le
    m k hk hWidth hA₀ hA.le hLower hUpper r hr hRadius U hU hSub hCount j hj hArc hRate
    hM.le hB hH hHB (by positivity : 0 < ε/2)
  filter_upwards [hMom,hClip] with n hn hcl left P
  let H' (p : Path × ℝ) := H (clipRingMassPath M p.1,p.2)
  have hN : Integrable (fun f ↦ ‖f‖^2) P ∧ (∫ f, ‖f‖^2 ∂P) ≤ C := by
    have he : ringBlockMassJointMomentReadout (k n+1) 2 0 0 = fun f : Path ↦ ‖f‖^2 := by
      funext f
      simp only [ringBlockMassJointMomentReadout,pow_zero,mul_one]
    simpa only [he] using hn left
  have hAp := abs_integral_profileScalarResamplingTest_sub_clipped_le
    (measurable_ringPathScaledLogMassChord (k n) ((m n+2:ℕ):ℝ) (j n)) γ P hM hB hH.continuous.measurable hHB hN.1
  let a := ∫ f, profileScalarResamplingTest (ringPathScaledLogMassChord (k n) ((m n+2:ℕ):ℝ) (j n)) γ H f ∂P
  let b := ∫ f, profileScalarResamplingTest (ringPathScaledLogMassChord (k n) ((m n+2:ℕ):ℝ) (j n)) γ H' f ∂P
  have h₁ : |a-b| < ε/2 :=
    (hAp.trans (mul_le_mul_of_nonneg_left hN.2 (by positivity))).trans_lt hSmall
  have h₂ : |b| ≤ ε/2 := hcl left
  change |a| < ε
  have hEq : a = (a-b)+b := by ring
  rw [hEq]
  exact (abs_add_le _ _).trans_lt (by linarith only [h₁,h₂])

set_option maxHeartbeats 9000000 in
theorem tendsto_ringWindowMassProfileLogMassChordProbability_of_profileLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val)
    (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (left : ℕ → Bool) {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassProfileLogMassChordProbability (W := m n+2) (k n) (left n) (U n) (j n))
      atTop (𝓝 (Q.prod nearOriginRingMesoscopicGaussianProbability)) := by
  apply tendsto_profileScalarJointLaw_of_resampling _ hQ nearOriginRingMesoscopicGaussianProbability
    (fun n ↦ ringPathScaledLogMassChord (k n) ((m n+2:ℕ):ℝ) (j n))
    (fun n ↦ measurable_ringPathScaledLogMassChord _ _ _)
  intro H K B hH hHB
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hB : 0 ≤ B := (abs_nonneg _).trans (hHB (0,0))
  have h := eventually_integral_ringWindowProfile_logMassChord_sub_average_lt
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount j hj hArc hRate hB hH hHB hε
  filter_upwards [h] with n hn
  rw [Real.dist_eq,sub_zero]
  exact hn (left n)

end NHBandPoisson
