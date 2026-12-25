module

public import NHBandPoisson.CriticalRingWindowLogMassChord
public import NHBandPoisson.LinearFunctionalStableResampling
public import NHBandPoisson.RingMassPathClipping
public import NHBandPoisson.RingWindowMassGridReadout

/-! A growing log-mass chord decouples from the clipped profile
under the near-origin eigenline law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def ringPathScaledLogMassChord (k : ℕ) (W : ℝ) (j : Fin (k+1)) (f : Path) : ℝ :=
  ringScaledLogMassChord W 0 j (fun i ↦ f (quadraticRingSiteTime i))

theorem measurable_ringPathScaledLogMassChord (k : ℕ) (W : ℝ) (j : Fin (k+1)) :
    Measurable (ringPathScaledLogMassChord k W j) :=
  (measurable_ringScaledLogMassChord _ _ _).comp (measurable_pi_iff.mpr
    fun i ↦ ContinuousMap.measurable_eval (quadraticRingSiteTime i))

def nearOriginRingMesoscopicGaussianProbability : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (3/2:ℝ).toNNReal,inferInstance⟩

theorem ae_rightKernel_ringPathScaledLogMassChord_eq_prefix
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (hz : ‖z‖ ≤ 1) (j : Fin (k+1)) :
    ringPathScaledLogMassChord k ((m+2:ℕ):ℝ) j ∘ markedRingScaledBlockMassReadout (W := m+2) k
      =ᵐ[rightPointwiseEigenlineKernel (m+1) k z]
    ringScaledPrefixLogIncrement ((m+2:ℕ):ℝ) j ∘
      (pinnedIncrementEquiv k ∘ markedLogMassProfile) := by
  filter_upwards [ae_rightKernel_scaledMassReadout_at_site m k hk z hz,
    ae_rightPointwiseEigenlineKernel_scaledLogMassChord_eq_prefix m k hk z j] with P hGrid hChord
  change ringPathScaledLogMassChord k ((m+2:ℕ):ℝ) j (markedRingScaledBlockMassReadout k P) = _
  unfold ringPathScaledLogMassChord
  rw [show (fun i ↦ markedRingScaledBlockMassReadout k P (quadraticRingSiteTime i)) =
    scaledPhysicalBlockMass P from funext hGrid]
  exact hChord

set_option maxHeartbeats 8000000 in
theorem tendsto_integral_rightKernel_clippedProfile_logMassChord_sub_average_zero
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val)
    (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    {H : Path × ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (hHB : ∀ p, |H p| ≤ B) :
    Tendsto (fun n ↦
      let κ := rightPointwiseEigenlineKernel (m n+1) (k n) (z n)
      let F := markedRingScaledBlockMassReadout (W := m n+2) (k n)
      let X := ringPathScaledLogMassChord (k n) ((m n+2:ℕ):ℝ) (j n)
      ∫ P, H (clipRingMassPath M (F P),X (F P))-
        (∫ x, H (clipRingMassPath M (F P),x) ∂gaussianReal 0 (3/2:ℝ).toNNReal) ∂κ)
      atTop (𝓝 0) := by
  let γ := gaussianReal 0 (3/2:ℝ).toNNReal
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
  obtain ⟨v,hV,_,hNorm,hVar,hTV⟩ := exists_tendsto_tvDist_rightEigenlinePrefixProduct_near_origin_of_sublinear
    m k z hk hWidth hBulk hA₀ hA hLower hUpper hEnergy j hj hArc hRate
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  let a (n : ℕ) := Real.sqrt (W n)
  have ha (n : ℕ) : 0 < a n := Real.sqrt_pos.mpr (hW n)
  let D (n : ℕ) := ringNormalizedPrefixEval (j n)
  have hSize : Tendsto (fun n ↦ (∑ i, |(v n).val i|)/(a n*D n (v n))) atTop (𝓝 0) := by
    have ht := ((Real.continuous_sqrt.tendsto 0).comp
      hRate).const_mul 36
    rw [Real.sqrt_zero,mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mul_pos (ha n) (hV n)).le) ?_ ht
    filter_upwards [hVar.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 3/2))] with n hn
    have hBound : (∑ i, |(v n).val i|) ≤ (36*Real.sqrt ((j n).val:ℝ))*D n (v n) := by
      refine (hNorm n).trans ?_
      have h := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ 36*Real.sqrt ((j n).val:ℝ) by positivity)
      change (36*Real.sqrt ((j n).val:ℝ))*(1/2) ≤ _ at h
      convert h using 1
      ring
    rw [mul_comm (a n) (D n (v n)),← div_div]
    refine (div_le_div_of_nonneg_right ((div_le_iff₀ (hV n)).2 hBound) (ha n).le).trans_eq ?_
    change 36*Real.sqrt ((j n).val:ℝ)/Real.sqrt (W n) =
      36*Real.sqrt (((j n).val:ℝ)/W n)
    rw [Real.sqrt_div (Nat.cast_nonneg _),mul_div_assoc]
  have h := tendsto_stableRingJointTest_resamplingError_zero_of_linearFunctionalSplit
    (fun n ↦ k n+1) a ha (fun n ↦ rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n))
    D v hV γ hTV hSize G hG hB (fun _ _ ↦ hHB _) hω hωm hω₀ hStable
  refine h.congr fun n ↦ ?_
  let T (P : BandMatrix (m n+2) (k n+1)) := pinnedIncrementEquiv (k n) (markedLogMassProfile P)
  let X := ringScaledPrefixLogIncrement ((m n+2:ℕ):ℝ) (j n)
  let V (y : RingIncrements (k n+1)) := G n (y,X y)-(∫ x, G n (y,x) ∂γ)
  let κ := rightPointwiseEigenlineKernel (m n+1) (k n) (z n)
  have hT : Measurable T := (pinnedIncrementEquiv (k n)).continuous.measurable.comp measurable_markedLogMassProfile
  have hX : Measurable X := (continuous_ringScaledPrefixLogIncrement _ _).measurable
  have hV : Measurable V := ((hG n).comp (measurable_id.prodMk hX)).sub
    (hG n).stronglyMeasurable.integral_prod_right'.measurable
  change (∫ y, V y ∂κ.map T) = _
  rw [integral_map hT.aemeasurable hV.aestronglyMeasurable]
  have hz : ‖z n‖ ≤ 1 := by nlinarith only [hBulk n,sq_nonneg (‖z n‖-1)]
  apply integral_congr_ae
  filter_upwards [ae_rightKernel_ringPathScaledLogMassChord_eq_prefix (m n) (k n) (hk n) (z n) hz (j n)] with P hP
  change ringPathScaledLogMassChord (k n) ((m n+2:ℕ):ℝ) (j n)
    (markedRingScaledBlockMassReadout (k n) P) = X (T P) at hP
  rw [hP]
  rfl

end NHBandPoisson
