module

public import NHBandPoisson.RingWindowSignedKernelIntegral
public import NHBandPoisson.RingWindowMassRotation
public import NHBandPoisson.BoundedJointResampling

/-! Uniform weak convergence of right-kernel readouts transfers to
the original eigenline sampling law in a spectral window. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction Topology

namespace NHBandPoisson

set_option maxHeartbeats 6500000 in
theorem tendsto_ringWindowPhysicalBlockMass_readout_of_kernelTests
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (F : ∀ n, (Fin (k n+1) → ℝ) → Y) (hF : ∀ n, Measurable (F n))
    (Q : ProbabilityMeasure Y)
    (hPointwise : ∀ z : ℕ → ℂ, (∀ n, ‖z n‖ ≤ r n) → ∀ H : Y →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ M, H (F n (scaledPhysicalBlockMass M)) ∂
        rightPointwiseEigenlineKernel (m n+1) (k n) (z n)) atTop
          (𝓝 (∫ y, H y ∂(Q : Measure Y)))) :
    Tendsto (fun n ↦ (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)).map
      (F n)) atTop (𝓝 Q) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro H
  let a := ∫ y, H y ∂(Q : Measure Y)
  let G (y : Y) := H y-a
  have hH : Measurable H := H.continuous.measurable
  have hG : Measurable G := hH.sub_const _
  have hHB (y : Y) : |H y| ≤ ‖H‖ := by
    simpa only [Real.norm_eq_abs] using H.norm_coe_le_norm y
  have ha : |a| ≤ ‖H‖ := abs_integral_le_bound_of_forall_abs_le _ hHB
  have hGB (y : Y) : |G y| ≤ 2*‖H‖ :=
    (abs_sub _ _).trans ((add_le_add (hHB y) ha).trans_eq (by ring))
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let J (n : ℕ) (z : ℂ) := ∫ M, H (F n (scaledPhysicalBlockMass M))
    ∂rightPointwiseEigenlineKernel (m n+1) (k n) z
  have hS (n : ℕ) : (S n).Nonempty :=
    ⟨0,by change ‖(0:ℂ)‖ ≤ r n; simpa only [norm_zero] using hr n⟩
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hUnif := eventually_forall_mem_of_tendsto_along_selections S hS J a
    (fun z hz ↦ hPointwise z hz H) (Metric.ball a (ε/2)) (Metric.ball_mem_nhds a (half_pos hε))
  filter_upwards [hUnif,hCount] with n hn hPos
  let T := scaledPhysicalBlockMass (W := m n+2) (L := k n+1)
  let μ := ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)
  let P := μ.map (F n)
  have hT : Measurable T := measurable_scaledPhysicalBlockMass _ _
  have hCond (z : ℂ) (hz : ‖z‖ ≤ r n) :
      |∫ M, G (F n (T M)) ∂rightPointwiseEigenlineKernel (m n+1) (k n) z| ≤ ε/2 := by
    let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
    let _ := isMarkovKernel_rightPointwiseEigenlineKernel (m n+1) (k n) (hk n)
    have hI : Integrable (fun M ↦ H (F n (T M))) κ :=
      integrable_of_measurable_abs_le (hH.comp ((hF n).comp hT)) (fun M ↦ hHB _)
    change |∫ M, H (F n (T M))-a ∂κ| ≤ _
    rw [integral_sub hI (integrable_const _),integral_const,probReal_univ,one_smul]
    exact (by simpa only [Real.dist_eq] using Metric.mem_ball.mp (hn z hz) :
      |J n z-a| < ε/2).le
  have h := abs_integral_ringWindowMarkProbability_le_of_uniform_rightKernel (hk n) (F n 0)
    (left n) (hU n) hPos (hSub n) ((hF n).comp hT) hG (by positivity) (half_pos hε).le hGB hCond
  rw [← ringWindowMarkProbability_map 0 (left n) (U n) hT (hF n)] at h
  change |∫ y, H y-a ∂(P : Measure Y)| ≤ ε/2 at h
  have hI : Integrable H (P : Measure Y) := integrable_of_measurable_abs_le hH hHB
  rw [integral_sub hI (integrable_const _),integral_const,probReal_univ,one_smul] at h
  rw [Real.dist_eq]
  exact h.trans_lt (half_lt_self hε)

end NHBandPoisson
