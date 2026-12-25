module

public import NHBandPoisson.CriticalRingClippedProfileLogEdge
public import NHBandPoisson.RingWindowSignedKernelIntegral

/-! The conditional resampling estimate holds uniformly on shrinking
spectral disks and transfers to expected eigenpair sampling. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

local notation "γ" => gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal

def ringProfileLogEdgeResamplingTest (k : ℕ) (W : ℝ) (H : Path × ℝ → ℝ) (f : Path) : ℝ :=
  H (f,ringPathScaledLogEdge k W 0 f)-(∫ x, H (f,x) ∂γ)

theorem measurable_ringProfileLogEdgeResamplingTest (k : ℕ) (W : ℝ)
    {H : Path × ℝ → ℝ} (hH : Measurable H) :
    Measurable (ringProfileLogEdgeResamplingTest k W H) :=
  (hH.comp (measurable_id.prodMk (measurable_ringPathScaledLogEdge _ _ _))).sub
    hH.stronglyMeasurable.integral_prod_right'.measurable

theorem abs_ringProfileLogEdgeResamplingTest_le (k : ℕ) (W : ℝ)
    {H : Path × ℝ → ℝ} {B : ℝ} (hB : ∀ p, |H p| ≤ B) (f : Path) :
    |ringProfileLogEdgeResamplingTest k W H f| ≤ 2*B :=
  (abs_sub _ _).trans ((add_le_add (hB _) (abs_integral_le_bound_of_forall_abs_le γ
    (fun x ↦ hB (f,x)))).trans_eq (by ring))

set_option maxHeartbeats 7000000 in
theorem eventually_integral_ringWindow_clippedProfile_logEdge_sub_average_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    {H : Path × ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (hHB : ∀ p, |H p| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ left : Bool,
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure Path)
      let H' (p : Path × ℝ) := H (clipRingMassPath M p.1,p.2)
      |∫ f, ringProfileLogEdgeResamplingTest (k n) ((m n+2:ℕ):ℝ) H' f ∂P| ≤ ε := by
  let H' (p : Path × ℝ) := H (clipRingMassPath M p.1,p.2)
  let G (n : ℕ) := ringProfileLogEdgeResamplingTest (k n) ((m n+2:ℕ):ℝ) H'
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
    have h := tendsto_integral_rightKernel_clippedProfile_logEdge_sub_average_zero
      m k x hk hK hWidth hx hA₀ hLower hUpper hE' hM hB hH hHB
    change Tendsto (fun n ↦ V n (x n)) atTop (𝓝 0) at h
    exact h.congr' (heq.mono fun n hn ↦ congrArg (V n) hn)
  have hForall := eventually_forall_mem_of_tendsto_along_selections S hS V 0 hAll
    (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hForall,hCount] with n hn hPos left P H''
  have hH' : Measurable H' := hH.continuous.measurable.comp
    ((((lipschitzWith_clipRingMassPath M).continuous.measurable).comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable (G n) := measurable_ringProfileLogEdgeResamplingTest _ _ hH'
  have hGB : ∀ f, |G n f| ≤ 2*B := abs_ringProfileLogEdgeResamplingTest_le _ _ (fun p ↦ hHB (clipRingMassPath M p.1,p.2))
  have hUnif (z : ℂ) (hz : ‖z‖ ≤ r n) : |V n z| ≤ ε := by
    have h := Metric.mem_ball.mp (hn z hz)
    rw [Real.dist_eq,sub_zero] at h
    exact h.le
  exact abs_integral_ringWindowMarkProbability_le_of_uniform_rightKernel (hk n) _ left
    (hU n) hPos (hSub n) (measurable_markedRingScaledBlockMassReadout _ _) hG
    (mul_nonneg (by norm_num) hB) hε.le hGB hUnif

end NHBandPoisson
