module

public import NHBandPoisson.CriticalRingClippedProfileVectorRefresh
public import NHBandPoisson.CriticalRingWindowLogEdgeVector
public import NHBandPoisson.CriticalRingWindowClippedProfileLogEdge

/-! The clipped-profile refresh estimate transfers from the
right-kernel law to physical window sampling in both orientations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

local notation "Path" => C(unitInterval, ℝ)
local notation "E" => EuclideanSpace ℝ ι

def ringPathScaledLogEdgeVector (k : ℕ) (W : ℝ) (j : ι → Fin (k+1)) (f : Path) : E :=
  ringPhysicalScaledLogEdgeVector W j (fun b ↦ f (quadraticRingSiteTime b))

theorem measurable_ringPathScaledLogEdgeVector (k : ℕ) (W : ℝ) (j : ι → Fin (k+1)) :
    Measurable (ringPathScaledLogEdgeVector k W j) :=
  (measurable_ringPhysicalScaledLogEdgeVector W j).comp (Measurable.of_eval
    fun b ↦ ContinuousMap.measurable_eval (quadraticRingSiteTime b))

theorem ae_rightKernel_ringPathScaledLogEdgeVector_eq_increment
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (hz : ‖z‖ ≤ 1) (j : ι → Fin (k+1)) :
    ringPathScaledLogEdgeVector k ((m+2:ℕ):ℝ) j ∘ markedRingScaledBlockMassReadout (W := m+2) k
      =ᵐ[rightPointwiseEigenlineKernel (m+1) k z]
    ringScaledLogIncrementVector ((m+2:ℕ):ℝ) j ∘ (pinnedIncrementEquiv k ∘ markedLogMassProfile) := by
  let κ := rightPointwiseEigenlineKernel (m+1) k z
  have hAE : ∀ᵐ P ∂κ, ∀ i : ι,
      ringScaledLogMassEdge ((m+2:ℕ):ℝ) (j i) (scaledPhysicalBlockMass P) =
      ringScaledLogIncrementCoordinate ((m+2:ℕ):ℝ) (j i) (pinnedIncrementEquiv k (markedLogMassProfile P)) :=
    ae_all_iff.mpr fun i ↦ ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment_at m k hk z (j i)
  filter_upwards [ae_rightKernel_scaledMassReadout_at_site m k hk z hz,hAE] with P hGrid hVec
  unfold ringPathScaledLogEdgeVector
  change ringPhysicalScaledLogEdgeVector ((m+2:ℕ):ℝ) j
    (fun b ↦ markedRingScaledBlockMassReadout k P (quadraticRingSiteTime b)) = _
  rw [show (fun b ↦ markedRingScaledBlockMassReadout k P (quadraticRingSiteTime b)) =
    scaledPhysicalBlockMass P from funext hGrid]
  exact congrArg (WithLp.toLp 2) (funext hVec)

set_option maxHeartbeats 9000000 in
theorem eventually_integral_ringWindow_clippedProfileVector_refreshError_le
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
    (b : ∀ n, Fin (k n+1)) (d : ι → ℕ) (i : ι)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    {H : Path × E → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (hHB : ∀ p, |H p| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ left : Bool,
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) left (U n) : Measure Path)
      let j (a : ι) := b n+Fin.ofNat (k n+1) (d a)
      |∫ f, markedGaussianCoordinateRefreshTest nearOriginRingMicroscopicVariance.toNNReal i
        (nearOriginRingMicroscopicRegression d i) H
        (clipRingMassPath M f,ringPathScaledLogEdgeVector (k n) ((m n+2:ℕ):ℝ) j f) ∂P| ≤ ε := by
  let j (n : ℕ) (a : ι) := b n+Fin.ofNat (k n+1) (d a)
  let a := nearOriginRingMicroscopicRegression d i
  let G := markedGaussianCoordinateRefreshTest nearOriginRingMicroscopicVariance.toNNReal i a H
  let V (n : ℕ) (f : Path) := G (clipRingMassPath M f,ringPathScaledLogEdgeVector (k n) ((m n+2:ℕ):ℝ) (j n) f)
  let F (n : ℕ) := markedRingScaledBlockMassReadout (W := m n+2) (k n)
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let D (n : ℕ) (z : ℂ) := ∫ P, V n (F n P) ∂rightPointwiseEigenlineKernel (m n+1) (k n) z
  have hG : Measurable G := measurable_markedGaussianCoordinateRefreshTest _ _ _ hH.continuous.measurable
  have hV (n : ℕ) : Measurable (V n) := hG.comp
    ((lipschitzWith_clipRingMassPath M).continuous.measurable.prodMk (measurable_ringPathScaledLogEdgeVector _ _ _))
  have hS (n : ℕ) : (S n).Nonempty :=
    ⟨0,by change ‖(0:ℂ)‖ ≤ r n; simpa only [norm_zero] using hr n⟩
  have hAll (z : ℕ → ℂ) (hz : ∀ n, z n ∈ S n) : Tendsto (fun n ↦ D n (z n)) atTop (𝓝 0) := by
    have hE := tendsto_length_mul_norm_sq_of_disk (fun n ↦ show ‖z n‖ ≤ r n from hz n) hRadius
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
    have h := tendsto_clippedProfileLogVector_refreshError_zero
      m k x hk hK hWidth hx hA₀ hLower hUpper hE' b d i hM hB hH hHB
    refine h.congr' ?_
    filter_upwards [heq] with n hn
    rw [← hn]
    let W : ℝ := (m n+2:ℕ)
    let κ := rightPointwiseEigenlineKernel (m n+1) (k n) (x n)
    let T := pinnedIncrementEquiv (k n) ∘ markedLogMassProfile (W := m n+2)
    let E₀ (y : RingIncrements (k n+1)) := G (clipRingMassPath M (ringScaledBlockMassReadout (k n+1) W y),
      ringScaledLogIncrementVector W (j n) y)
    have hT : Measurable T := (pinnedIncrementEquiv (k n)).continuous.measurable.comp measurable_markedLogMassProfile
    have hE₀ : Measurable E₀ := hG.comp
      ((((lipschitzWith_clipRingMassPath M).continuous.comp
        (continuous_ringScaledBlockMassReadout (Nat.succ_pos (k n)) W)).measurable).prodMk
          (measurable_ringScaledLogIncrementVector _ _))
    change (∫ y, E₀ y ∂κ.map T) = ∫ P, V n (F n P) ∂κ
    rw [integral_map hT.aemeasurable hE₀.aestronglyMeasurable]
    have hx' : ‖x n‖ ≤ 1 := by nlinarith only [hx n,sq_nonneg (‖x n‖-1)]
    apply integral_congr_ae
    filter_upwards [ae_rightKernel_ringPathScaledLogEdgeVector_eq_increment
      (m n) (k n) (hk n) (x n) hx' (j n)] with P hP
    change ringPathScaledLogEdgeVector (k n) W (j n) (F n P) =
      ringScaledLogIncrementVector W (j n) (T P) at hP
    change G (clipRingMassPath M (F n P),ringScaledLogIncrementVector W (j n) (T P)) =
      G (clipRingMassPath M (F n P),ringPathScaledLogEdgeVector (k n) W (j n) (F n P))
    rw [hP]
  have hForall := eventually_forall_mem_of_tendsto_along_selections S hS D 0 hAll
    (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hForall,hCount] with n hn hPos left
  have hUnif (z : ℂ) (hz : ‖z‖ ≤ r n) : |D n z| ≤ ε := by
    have h := Metric.mem_ball.mp (hn z hz)
    rw [Real.dist_eq,sub_zero] at h
    exact h.le
  exact abs_integral_ringWindowMarkProbability_le_of_uniform_rightKernel (hk n) _ left
    (hU n) hPos (hSub n) (measurable_markedRingScaledBlockMassReadout _ _) (hV n)
    (mul_nonneg (by norm_num) hB) hε.le
    (fun _ ↦ abs_markedGaussianCoordinateRefreshTest_le _ _ _ hHB _) hUnif

end NHBandPoisson
