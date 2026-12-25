module

public import NHBandPoisson.CriticalRingLogEdgeOffsets
public import NHBandPoisson.CriticalRingWindowLogEdgeLaw
public import NHBandPoisson.RingWindowBlockMassReadoutLimit

/-! Joint microscopic Gaussian convergence for any finite collection
of edges in the physical near-origin spectral-window experiment. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

def ringPhysicalScaledLogEdgeVector {L : ℕ} (W : ℝ) (j : ι → Fin L) (x : Fin L → ℝ) : E :=
  WithLp.toLp 2 (fun i ↦ ringScaledLogMassEdge W (j i) x)

theorem measurable_ringPhysicalScaledLogEdgeVector {L : ℕ} (W : ℝ) (j : ι → Fin L) :
    Measurable (ringPhysicalScaledLogEdgeVector W j) := by
  have h : Continuous (WithLp.toLp 2 : (ι → ℝ) → E) := PiLp.continuous_toLp 2 _
  exact h.measurable.comp (Measurable.of_eval fun i ↦ measurable_ringScaledLogMassEdge W (j i))

theorem rightPointwiseEigenlineKernel_map_scaledLogEdgeVector (m k : ℕ) (hk : 4 ≤ k+1)
    (z : ℂ) (j : ι → Fin (k+1)) :
    (rightPointwiseEigenlineKernel (m+1) k z).map
      (ringPhysicalScaledLogEdgeVector ((m+2:ℕ):ℝ) j ∘ scaledPhysicalBlockMass (W := m+2)) =
      (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1))).map
        (ringScaledLogIncrementVector ((m+2:ℕ):ℝ) j) := by
  let W := m+2
  let L := k+1
  let κ := rightPointwiseEigenlineKernel (m+1) k z
  let T (P : BandMatrix W L) := pinnedIncrementEquiv k (markedLogMassProfile P)
  let F := ringScaledLogIncrementVector (W:ℝ) j
  let G := ringPhysicalScaledLogEdgeVector (W:ℝ) j ∘ scaledPhysicalBlockMass (W := W)
  have hT : Measurable T := (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  have hF : Measurable F := measurable_ringScaledLogIncrementVector _ _
  have hAE : ∀ᵐ M ∂κ, ∀ i, ringScaledLogMassEdge (W:ℝ) (j i) (scaledPhysicalBlockMass M) =
      ringScaledLogIncrementCoordinate (W:ℝ) (j i) (T M) :=
    ae_all_iff.mpr fun i ↦ ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment_at m k hk z (j i)
  have hEq : G =ᵐ[κ] F ∘ T := by
    filter_upwards [hAE] with M hM
    exact congrArg (WithLp.toLp 2) (funext hM)
  change κ.map G = (κ.map T).map F
  rw [Measure.map_map hF hT,Measure.map_congr hEq]

set_option maxHeartbeats 10000000 in
theorem tendsto_ringWindowPhysicalScaledLogEdgeVector_near_origin
    [DecidableEq ι]
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (d : ι → ℕ) :
    (nearOriginRingMicroscopicCovariance d).PosSemidef ∧
    Tendsto (fun n ↦ (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)).map
      (ringPhysicalScaledLogEdgeVector ((m n+2:ℕ):ℝ)
        (fun i ↦ b n+Fin.ofNat (k n+1) (d i)))) atTop
          (𝓝 (centeredMultivariateGaussianProbability (nearOriginRingMicroscopicCovariance d))) := by
  have hS := (tendsto_rightEigenlineScaledLogEdgeVector_near_origin
    m k (fun _ ↦ 0) hk hK hWidth (fun _ ↦ by norm_num) hA₀ hLower hUpper
    (by simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))) b d).1
  refine ⟨hS,?_⟩
  let j (n : ℕ) (i : ι) := b n+Fin.ofNat (k n+1) (d i)
  let F (n : ℕ) := ringPhysicalScaledLogEdgeVector ((m n+2:ℕ):ℝ) (j n)
  apply tendsto_ringWindowPhysicalBlockMass_readout_of_kernelTests
    m k hk r hr U hU hSub hCount left F (fun n ↦ measurable_ringPhysicalScaledLogEdgeVector _ _) _
  intro z hz H
  have hE := tendsto_length_mul_norm_sq_of_disk hz hRadius
  have hq : Tendsto (fun n ↦ ‖z n‖^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hE
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.succ_pos (k n))
  let x (n : ℕ) := if ‖z n‖^2 ≤ 1-(1/2:ℝ) then z n else 0
  have hx (n : ℕ) : ‖x n‖^2 ≤ 1-(1/2:ℝ) := by
    unfold x
    split_ifs with h
    · exact h
    · norm_num
  have heq : x =ᶠ[atTop] z := by
    filter_upwards [hq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1-1/2))] with n hn
    exact ite_eq_left (show ‖z n‖^2 ≤ 1-(1/2:ℝ) from hn.le)
  have hE' : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖x n‖^2) atTop (𝓝 0) := by
    apply hE.congr'
    filter_upwards [heq] with n hn
    rw [hn]
  have h := (tendsto_rightEigenlineScaledLogEdgeVector_near_origin
    m k x hk hK hWidth hx hA₀ hLower hUpper hE' b d).2
  have hTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h H
  apply hTest.congr'
  filter_upwards [heq] with n hn
  rw [← hn]
  let κ := rightPointwiseEigenlineKernel (m n+1) (k n) (x n)
  have hF : Measurable (F n ∘ scaledPhysicalBlockMass (W := m n+2)) :=
    (measurable_ringPhysicalScaledLogEdgeVector _ _).comp (measurable_scaledPhysicalBlockMass _ _)
  change _ = ∫ M, H ((F n ∘ scaledPhysicalBlockMass (W := m n+2)) M) ∂κ
  rw [← integral_map hF.aemeasurable H.continuous.measurable.aestronglyMeasurable]
  rw [show κ.map (F n ∘ scaledPhysicalBlockMass (W := m n+2)) = _ from
    rightPointwiseEigenlineKernel_map_scaledLogEdgeVector (m n) (k n) (hk n) (x n) (j n)]
  rfl

end NHBandPoisson
