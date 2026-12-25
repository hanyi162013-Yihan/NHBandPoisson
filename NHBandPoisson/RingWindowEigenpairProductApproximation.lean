module

public import NHBandPoisson.RingWindowEigenpairKernelLaw
public import NHBandPoisson.RingWindowOriginProfileTotalVariation

/-! In sufficiently small spectral windows the conditioned eigenpair
law is close to an independent product with its exact spectral marginal. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Metric Set
open scoped Topology ENNReal ProbabilityTheory

namespace NHBandPoisson

theorem tvDist_cond_ringEigenpairCountingMeasure_le_of_windowBound
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hPos : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (z₀ : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hBound : ∀ z ∈ U, tvDist (orientedRingPointwiseEigenlineKernel m k left z)
      (orientedRingPointwiseEigenlineKernel m k left z₀) ≤ ε) :
    tvDist
      (ProbabilityTheory.cond (orientedRingEigenpairCountingMeasure (m+2) (k+1) left) (U ×ˢ univ))
      ((ProbabilityTheory.cond (expectedSpectrum (matrixLaw (m+2) (k+1))) U).prod
        (orientedRingPointwiseEigenlineKernel m k left z₀)) ≤ ε := by
  let μ := expectedSpectrum (matrixLaw (m+2) (k+1))
  let ν := ProbabilityTheory.cond μ U
  let K := orientedRingPointwiseEigenlineKernel m k left
  let _ : IsMarkovKernel K := isMarkovKernel_orientedRingPointwiseEigenlineKernel m k hk left
  let _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure (by
    intro hz
    have he : μ.real U = 0 := by rw [measureReal_def,hz,ENNReal.toReal_zero]
    exact hPos.ne' he)
  let L := Kernel.const ℂ (K z₀)
  let _ : IsMarkovKernel L := by unfold L; infer_instance
  have hC := tvDist_compProd_le_of_ae ν K L hε (by
    filter_upwards [ae_cond_mem (μ := μ) hU] with z hz
    exact hBound z hz)
  rw [cond_orientedRingEigenpairCountingMeasure_eq_compProd m k hk left hU]
  change tvDist (ν ⊗ₘ K) (ν.prod (K z₀)) ≤ ε
  rw [show ν.prod (K z₀) = ν ⊗ₘ L from Measure.compProd_const.symm]
  exact hC

theorem exists_orientedRingEigenlineKernel_spectral_radius
    (m k : ℕ) (hk : 4 ≤ k+1) (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ (left : Bool) (z : ℂ), dist z z₀ ≤ d →
      tvDist (orientedRingPointwiseEigenlineKernel m k left z)
        (orientedRingPointwiseEigenlineKernel m k left z₀) ≤ ε := by
  have h (left : Bool) := tendsto_tvDist_orientedRingPointwiseEigenlineKernel_spectral_at m k hk left z₀
  have hE (left : Bool) : {z : ℂ | tvDist (orientedRingPointwiseEigenlineKernel m k left z)
      (orientedRingPointwiseEigenlineKernel m k left z₀) < ε} ∈ 𝓝 z₀ :=
    (h left).eventually (Iio_mem_nhds hε)
  obtain ⟨a,ha,hA⟩ := Metric.mem_nhds_iff.mp (hE false)
  obtain ⟨b,hb,hB⟩ := Metric.mem_nhds_iff.mp (hE true)
  let d := min a b / 2
  have hd : 0 < d := half_pos (lt_min ha hb)
  refine ⟨d,hd,fun left z hz ↦ ?_⟩
  have hMin : dist z z₀ < min a b := hz.trans_lt (half_lt_self (lt_min ha hb))
  cases left
  · exact (hA (show z ∈ ball z₀ a from hMin.trans_le (min_le_left _ _))).le
  · exact (hB (show z ∈ ball z₀ b from hMin.trans_le (min_le_right _ _))).le

set_option maxHeartbeats 12500000 in
theorem exists_spectral_window_radii_with_jointEigenpair_totalVariation
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (z₀ : ℕ → ℂ) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ (U : ℕ → Set ℂ), (∀ n, MeasurableSet (U n)) →
        (∀ n z, z ∈ U n → dist z (z₀ n) ≤ r n) →
        (∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) →
        ∀ left : ℕ → Bool, Tendsto (fun n ↦ tvDist
          (ProbabilityTheory.cond (orientedRingEigenpairCountingMeasure (m n+2) (k n+1) (left n))
            (U n ×ˢ univ))
          ((ProbabilityTheory.cond (expectedSpectrum (matrixLaw (m n+2) (k n+1))) (U n)).prod
            (orientedRingPointwiseEigenlineKernel (m n) (k n) (left n) (z₀ n)))) atTop (𝓝 0)) ∧
      ∀ n, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball (z₀ n) (r n)) := by
  let e (n : ℕ) := 1/((n+1:ℕ):ℝ)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hE : Tendsto e atTop (𝓝 0) := by
    simpa only [e,Nat.cast_add,Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  choose d hd hD using fun n ↦ exists_orientedRingEigenlineKernel_spectral_radius
    (m n) (k n) (hk n) (z₀ n) (he n)
  let r (n : ℕ) := min (e n) (d n)
  have hr (n : ℕ) : 0 < r n := lt_min (he n) (hd n)
  have hR : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n ↦ (hr n).le) (fun _ ↦ min_le_left _ _) hE
  refine ⟨r,hr,hR,?_,fun n ↦ expectedSpectrum_matrixLaw_real_ball_pos
    (by omega : 0 < m n+2) (Nat.succ_pos (k n)) (z₀ n) (hr n)⟩
  intro U hU hSub hCount left
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hE
  filter_upwards [hCount] with n hPos
  apply tvDist_cond_ringEigenpairCountingMeasure_le_of_windowBound (m n) (k n) (hk n) (left n)
    (hU n) hPos (z₀ n) (he n).le
  intro z hz
  exact hD n (left n) z ((hSub n z hz).trans (min_le_right _ _))

end NHBandPoisson
