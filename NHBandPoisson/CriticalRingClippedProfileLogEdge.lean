module

public import NHBandPoisson.CriticalRingCoordinateResampling
public import NHBandPoisson.RingMassPathClipping
public import NHBandPoisson.RingWindowMassGridReadout

/-! A test of a clipped mass path and its microscopic edge has the
same asymptotic expectation when the edge is independently Gaussian. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def ringPathScaledLogEdge (k : ℕ) (W : ℝ) (j : Fin (k+1)) (f : Path) : ℝ :=
  ringScaledLogMassEdge W j (fun i ↦ f (quadraticRingSiteTime i))

theorem measurable_ringPathScaledLogEdge (k : ℕ) (W : ℝ) (j : Fin (k+1)) :
    Measurable (ringPathScaledLogEdge k W j) :=
  (measurable_ringScaledLogMassEdge _ _).comp (measurable_pi_iff.mpr
    fun i ↦ ContinuousMap.measurable_eval (quadraticRingSiteTime i))

theorem ae_rightKernel_ringPathScaledLogEdge_eq_increment
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ringPathScaledLogEdge k ((m+2:ℕ):ℝ) 0 ∘ markedRingScaledBlockMassReadout (W := m+2) k
      =ᵐ[rightPointwiseEigenlineKernel (m+1) k z]
    ringScaledLogIncrementCoordinate ((m+2:ℕ):ℝ) 0 ∘
      (pinnedIncrementEquiv k ∘ markedLogMassProfile) := by
  filter_upwards [ae_rightKernel_scaledMassReadout_at_site m k hk z hz,
    ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment m k hk z] with M hGrid hEdge
  change ringPathScaledLogEdge k ((m+2:ℕ):ℝ) 0 (markedRingScaledBlockMassReadout k M) = _
  unfold ringPathScaledLogEdge
  rw [show (fun i ↦ markedRingScaledBlockMassReadout k M (quadraticRingSiteTime i)) =
    scaledPhysicalBlockMass M from funext hGrid]
  exact hEdge

set_option maxHeartbeats 8000000 in
theorem tendsto_integral_rightKernel_clippedProfile_logEdge_sub_average_zero
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    {H : Path × ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (hHB : ∀ p, |H p| ≤ B) :
    Tendsto (fun n ↦
      let κ := rightPointwiseEigenlineKernel (m n+1) (k n) (z n)
      let F := markedRingScaledBlockMassReadout (W := m n+2) (k n)
      let X := ringPathScaledLogEdge (k n) ((m n+2:ℕ):ℝ) 0
      ∫ P, H (clipRingMassPath M (F P),X (F P))-
        (∫ x, H (clipRingMassPath M (F P),x) ∂gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal) ∂κ)
      atTop (𝓝 0) := by
  let γ := gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
  let S (n : ℕ) := ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ)
  let F (n : ℕ) (y : RingIncrements (k n+1)) := clipRingMassPath M (S n y)
  let G (n : ℕ) (p : RingIncrements (k n+1) × ℝ) := H (F n p.1,p.2)
  have hF (n : ℕ) : Continuous (F n) := (lipschitzWith_clipRingMassPath M).continuous.comp
    (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _)
  have hG (n : ℕ) : Measurable (G n) := hH.continuous.measurable.comp
    (((hF n).measurable.comp measurable_fst).prodMk measurable_snd)
  let ω (u : ℝ) := (K:ℝ)*((Real.exp (2*u)-1)*M)
  have hω : Continuous ω := ((Real.continuous_exp.comp
    (continuous_id.const_mul 2)).sub continuous_const |>.mul_const M).const_mul _
  have hωm : Monotone ω := by
    intro u v huv
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sub_le_sub_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv (by norm_num))) _) hM) K.coe_nonneg
  have hω₀ : ω 0 = 0 := by simp [ω]
  have hStable (n : ℕ) (x y : RingIncrements (k n+1)) (t : ℝ) :
      |G n (x,t)-G n (y,t)| ≤ ω (∑ i, |x.val i-y.val i|) := by
    have h := hH.dist_le_mul (F n x,t) (F n y,t)
    rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (norm_clipped_ringScaledBlockMassReadout_sub_le (Nat.succ_pos (k n))
        (show 0 < ((m n+2:ℕ):ℝ) by positivity) x y hM) K.coe_nonneg)
  have h := tendsto_stableRingJointTest_logEdge_resamplingError_zero_of_near_origin
    m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy G hG hB (fun _ _ ↦ hHB _)
    hω hωm hω₀ hStable
  refine h.congr fun n ↦ ?_
  let T (P : BandMatrix (m n+2) (k n+1)) := pinnedIncrementEquiv (k n) (markedLogMassProfile P)
  let X := ringScaledLogIncrementCoordinate ((m n+2:ℕ):ℝ) (0:Fin (k n+1))
  let V (y : RingIncrements (k n+1)) := G n (y,X y)-(∫ x, G n (y,x) ∂γ)
  let κ := rightPointwiseEigenlineKernel (m n+1) (k n) (z n)
  have hT : Measurable T := (pinnedIncrementEquiv (k n)).continuous.measurable.comp measurable_markedLogMassProfile
  have hX : Measurable X := measurable_ringScaledLogIncrementCoordinate _ _
  have hV : Measurable V := ((hG n).comp (measurable_id.prodMk hX)).sub
    (hG n).stronglyMeasurable.integral_prod_right'.measurable
  change (∫ y, V y ∂κ.map T) = _
  rw [integral_map hT.aemeasurable hV.aestronglyMeasurable]
  have hz : ‖z n‖ ≤ 1 := by nlinarith only [hBulk n,sq_nonneg (‖z n‖-1)]
  apply integral_congr_ae
  filter_upwards [ae_rightKernel_ringPathScaledLogEdge_eq_increment (m n) (k n) (hk n) (z n) hz] with P hP
  change ringPathScaledLogEdge (k n) ((m n+2:ℕ):ℝ) 0
    (markedRingScaledBlockMassReadout (k n) P) = X (T P) at hP
  rw [hP]
  rfl

end NHBandPoisson
