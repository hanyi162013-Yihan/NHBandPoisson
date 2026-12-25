module

public import NHBandPoisson.CriticalRingEigenlineLogEdgePair
public import NHBandPoisson.CriticalRingWindowLogEdgeLaw
public import NHBandPoisson.RingWindowSignedKernelIntegral
public import NHBandPoisson.BoundedJointResampling

/-! The two-edge limit transfers to the original spectral-window
sampling law, with arbitrary starting edge and either orientation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def ringScaledLogMassEdgePair {L : ℕ} (W : ℝ) (i j : Fin L) (x : Fin L → ℝ) : ℝ × ℝ :=
  (ringScaledLogMassEdge W i x,ringScaledLogMassEdge W j x)

theorem measurable_ringScaledLogMassEdgePair {L : ℕ} (W : ℝ) (i j : Fin L) :
    Measurable (ringScaledLogMassEdgePair W i j) :=
  (measurable_ringScaledLogMassEdge _ _).prodMk (measurable_ringScaledLogMassEdge _ _)

theorem rightPointwiseEigenlineKernel_map_scaledLogMassEdgePair (m k : ℕ) (hk : 4 ≤ k+1)
    (z : ℂ) (i j : Fin (k+1)) :
    (rightPointwiseEigenlineKernel (m+1) k z).map
      (ringScaledLogMassEdgePair ((m+2:ℕ):ℝ) i j ∘ scaledPhysicalBlockMass (W := m+2)) =
      (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1))).map
        (fun y ↦ (ringScaledLogIncrementCoordinate ((m+2:ℕ):ℝ) i y,
          ringScaledLogIncrementCoordinate ((m+2:ℕ):ℝ) j y)) := by
  let W := m+2
  let L := k+1
  let κ := rightPointwiseEigenlineKernel (m+1) k z
  let T (P : BandMatrix W L) := pinnedIncrementEquiv k (markedLogMassProfile P)
  let F (y : RingIncrements L) := (ringScaledLogIncrementCoordinate (W:ℝ) i y,
    ringScaledLogIncrementCoordinate (W:ℝ) j y)
  let G := ringScaledLogMassEdgePair (W:ℝ) i j ∘ scaledPhysicalBlockMass (W := W)
  have hT : Measurable T := (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  have hF : Measurable F := (measurable_ringScaledLogIncrementCoordinate _ _).prodMk
    (measurable_ringScaledLogIncrementCoordinate _ _)
  have hEq : G =ᵐ[κ] F ∘ T := by
    filter_upwards [ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment_at m k hk z i,
      ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment_at m k hk z j] with M hi hj
    exact Prod.ext hi hj
  change κ.map G = (κ.map T).map F
  rw [Measure.map_map hF hT,Measure.map_congr hEq]

theorem ringWindowPhysicalBlockMassProbability_map_scaledLogEdgePair_shift
    (W L : ℕ) [NeZero L] (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) (i j : Fin L) :
    (ringWindowPhysicalBlockMassProbability W L left U).map (ringScaledLogMassEdgePair (W:ℝ) i (i+j)) =
      (ringWindowPhysicalBlockMassProbability W L left U).map (ringScaledLogMassEdgePair (W:ℝ) 0 j) := by
  let P := ringWindowPhysicalBlockMassProbability W L left U
  let T := cyclicBlockMassShift i
  let F := ringScaledLogMassEdgePair (W:ℝ) i (i+j)
  let G := ringScaledLogMassEdgePair (W:ℝ) 0 j
  have hEq : G ∘ T = F := by
    funext x
    unfold F G T ringScaledLogMassEdgePair ringScaledLogMassEdge cyclicBlockMassShift
    simp only [Function.comp_apply,finRotate_apply,zero_add]
    have h₁ : (1:Fin L)+i = i+1 := add_comm _ _
    have h₂ : j+i = i+j := add_comm _ _
    have h₃ : (j+1)+i = (i+j)+1 := by abel_nf
    rw [h₁,h₂,h₃]
  have hMap : (P : Measure (Fin L → ℝ)).map T = P := congrArg ProbabilityMeasure.toMeasure
    (ringWindowPhysicalBlockMassProbability_map_shift i left hU (W := W))
  apply ProbabilityMeasure.toMeasure_injective
  change (P : Measure (Fin L → ℝ)).map F = (P : Measure (Fin L → ℝ)).map G
  rw [← hEq,← Measure.map_map (measurable_ringScaledLogMassEdgePair _ _ _)
    (measurable_cyclicBlockMassShift i),hMap]

set_option maxHeartbeats 8500000 in
theorem eventually_uniform_integral_rightPointwise_logEdgePair_sub_le_of_referenceLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) {b : ℝ} (hB₀ : |b| ≤ 1)
    (hRef : Tendsto (fun n ↦ (quadraticRingZeroCoordinateDirection (k n)
      (by have := hk n; omega)).val (j n))
      atTop (𝓝 (nearOriginRingMicroscopicVariance*b)))
    (H : BoundedContinuousFunction (ℝ × ℝ) ℝ) {ε : ℝ} (hε : 0 < ε) :
    let a := ∫ p, H p ∂(gaussianPairFromSum nearOriginRingMicroscopicVariance.toNNReal b : Measure (ℝ × ℝ))
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      |(∫ M, H (ringScaledLogMassEdgePair ((m n+2:ℕ):ℝ) 0 (j n) (scaledPhysicalBlockMass M))
        ∂rightPointwiseEigenlineKernel (m n+1) (k n) z)-a| ≤ ε := by
  intro a
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let F (n : ℕ) := ringScaledLogMassEdgePair ((m n+2:ℕ):ℝ) 0 (j n) ∘
    scaledPhysicalBlockMass (W := m n+2)
  let V (n : ℕ) (z : ℂ) := ∫ M, H (F n M) ∂rightPointwiseEigenlineKernel (m n+1) (k n) z
  have hS (n : ℕ) : (S n).Nonempty :=
    ⟨0,by change ‖(0:ℂ)‖ ≤ r n; simpa only [norm_zero] using hr n⟩
  have hAll (z : ℕ → ℂ) (hz : ∀ n, z n ∈ S n) : Tendsto (fun n ↦ V n (z n)) atTop (𝓝 a) := by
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
    have h := tendsto_rightEigenlineScaledLogEdgePair_near_origin_of_referenceLimit
      m k x hk hK hWidth hx hA₀ hLower hUpper hE' j hB₀ hRef
    have hTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h H
    apply hTest.congr'
    filter_upwards [heq] with n hn
    rw [← hn]
    let κ := rightPointwiseEigenlineKernel (m n+1) (k n) (x n)
    have hF : Measurable (F n) := (measurable_ringScaledLogMassEdgePair _ _ _).comp
      (measurable_scaledPhysicalBlockMass _ _)
    change _ = ∫ M, H (F n M) ∂κ
    rw [← integral_map hF.aemeasurable H.continuous.measurable.aestronglyMeasurable]
    change _ = ∫ p, H p ∂κ.map (F n)
    rw [show κ.map (F n) = _ from
      rightPointwiseEigenlineKernel_map_scaledLogMassEdgePair (m n) (k n) (hk n) (x n) 0 (j n)]
    rfl
  have hForall := eventually_forall_mem_of_tendsto_along_selections S hS V a hAll
    (Metric.ball a ε) (Metric.ball_mem_nhds a hε)
  filter_upwards [hForall] with n hn z hz
  have h := Metric.mem_ball.mp (hn z hz)
  rw [Real.dist_eq] at h
  exact h.le

set_option maxHeartbeats 9500000 in
theorem tendsto_ringWindowPhysicalScaledLogEdgePair_near_origin_of_referenceLimit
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
    (left : ℕ → Bool) (i : ∀ n, Fin (k n+1))
    (j : ∀ n, Fin (k n+1)) {b : ℝ} (hB₀ : |b| ≤ 1)
    (hRef : Tendsto (fun n ↦ (quadraticRingZeroCoordinateDirection (k n)
      (by have := hk n; omega)).val (j n))
      atTop (𝓝 (nearOriginRingMicroscopicVariance*b))) :
    Tendsto (fun n ↦
      (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)).map
        (ringScaledLogMassEdgePair ((m n+2:ℕ):ℝ) (i n) (i n+j n)))
      atTop (𝓝 (gaussianPairFromSum nearOriginRingMicroscopicVariance.toNNReal b)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro H
  let a := ∫ p, H p ∂(gaussianPairFromSum nearOriginRingMicroscopicVariance.toNNReal b : Measure (ℝ × ℝ))
  let G (p : ℝ × ℝ) := H p-a
  have hH : Measurable H := H.continuous.measurable
  have hG : Measurable G := hH.sub_const _
  have hHB (p : ℝ × ℝ) : |H p| ≤ ‖H‖ := by
    simpa only [Real.norm_eq_abs] using H.norm_coe_le_norm p
  have ha : |a| ≤ ‖H‖ := abs_integral_le_bound_of_forall_abs_le _ hHB
  have hGB (p : ℝ × ℝ) : |G p| ≤ 2*‖H‖ :=
    (abs_sub _ _).trans ((add_le_add (hHB p) ha).trans_eq (by ring))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hUnif := eventually_uniform_integral_rightPointwise_logEdgePair_sub_le_of_referenceLimit
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius j hB₀ hRef H (half_pos hε)
  filter_upwards [hUnif,hCount] with n hn hPos
  let W := m n+2
  let L := k n+1
  let T := scaledPhysicalBlockMass (W := W) (L := L)
  let E := ringScaledLogMassEdgePair (W:ℝ) (0:Fin L) (j n)
  let μ := ringWindowPhysicalBlockMassProbability W L (left n) (U n)
  let P := μ.map E
  have hT : Measurable T := measurable_scaledPhysicalBlockMass W L
  have hE : Measurable E := measurable_ringScaledLogMassEdgePair _ _ _
  have hCond (z : ℂ) (hz : ‖z‖ ≤ r n) :
      |∫ M, G (E (T M)) ∂rightPointwiseEigenlineKernel (m n+1) (k n) z| ≤ ε/2 := by
    let κ := rightPointwiseEigenlineKernel (m n+1) (k n) z
    let _ := isMarkovKernel_rightPointwiseEigenlineKernel (m n+1) (k n) (hk n)
    have hI : Integrable (fun M ↦ H (E (T M))) κ :=
      integrable_of_measurable_abs_le (hH.comp (hE.comp hT)) (fun M ↦ hHB _)
    change |∫ M, H (E (T M))-a ∂κ| ≤ _
    rw [integral_sub hI (integrable_const _),integral_const,probReal_univ,one_smul]
    exact hn z hz
  have hB := abs_integral_ringWindowMarkProbability_le_of_uniform_rightKernel (hk n) (E 0)
    (left n) (hU n) hPos (hSub n) (hE.comp hT) hG (by positivity) (half_pos hε).le hGB hCond
  have hP : P = ringWindowMarkProbability (E 0) (left n) (U n) (E ∘ T) :=
    ringWindowMarkProbability_map 0 (left n) (U n) hT hE
  rw [← hP] at hB
  have hHI : Integrable H (P : Measure (ℝ × ℝ)) := integrable_of_measurable_abs_le hH hHB
  change |∫ p, H p-a ∂(P : Measure (ℝ × ℝ))| ≤ ε/2 at hB
  rw [integral_sub hHI (integrable_const _),integral_const,probReal_univ,one_smul] at hB
  change dist (∫ p, H p ∂(μ.map
    (ringScaledLogMassEdgePair (W:ℝ) (i n) (i n+j n)) : Measure (ℝ × ℝ))) a < ε
  rw [ringWindowPhysicalBlockMassProbability_map_scaledLogEdgePair_shift W L (left n) (hU n) (i n) (j n),
    Real.dist_eq]
  exact hB.trans_lt (half_lt_self hε)


set_option maxHeartbeats 8500000 in
theorem eventually_uniform_integral_rightPointwise_logEdgePair_sub_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) (d : ℕ) (hj : ∀ᶠ n in atTop, (j n).val = d)
    (H : BoundedContinuousFunction (ℝ × ℝ) ℝ) {ε : ℝ} (hε : 0 < ε) :
    let a := ∫ p, H p ∂(nearOriginRingMicroscopicGaussianPair d : Measure (ℝ × ℝ))
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      |(∫ M, H (ringScaledLogMassEdgePair ((m n+2:ℕ):ℝ) 0 (j n) (scaledPhysicalBlockMass M))
        ∂rightPointwiseEigenlineKernel (m n+1) (k n) z)-a| ≤ ε := by
  have hb : |quadraticRingZeroGreenRoot^d| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) abs_quadraticRingZeroGreenRoot_lt_one.le
  exact eventually_uniform_integral_rightPointwise_logEdgePair_sub_le_of_referenceLimit
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius j hb
    (tendsto_quadraticRingZeroCoordinateDirection_at_offset _ hK j d hj) H hε

set_option maxHeartbeats 9500000 in
theorem tendsto_ringWindowPhysicalScaledLogEdgePair_near_origin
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
    (left : ℕ → Bool) (i j : ∀ n, Fin (k n+1)) (d : ℕ) (hj : ∀ᶠ n in atTop, (j n).val = d) :
    Tendsto (fun n ↦
      (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)).map
        (ringScaledLogMassEdgePair ((m n+2:ℕ):ℝ) (i n) (i n+j n)))
      atTop (𝓝 (nearOriginRingMicroscopicGaussianPair d)) := by
  have hb : |quadraticRingZeroGreenRoot^d| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) abs_quadraticRingZeroGreenRoot_lt_one.le
  exact tendsto_ringWindowPhysicalScaledLogEdgePair_near_origin_of_referenceLimit
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount left i j hb
    (tendsto_quadraticRingZeroCoordinateDirection_at_offset _ hK j d hj)

theorem tendsto_ringWindowPhysicalScaledLogEdgePair_of_long_separation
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
    (left : ℕ → Bool) (i j : ∀ n, Fin (k n+1))
    (hNear : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hFar : Tendsto (fun n ↦ k n+1-(j n).val) atTop atTop) :
    Tendsto (fun n ↦
      (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)).map
        (ringScaledLogMassEdgePair ((m n+2:ℕ):ℝ) (i n) (i n+j n)))
      atTop (𝓝 ((centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal).prod
        (centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal))) := by
  have hRef := tendsto_quadraticRingZeroCoordinateDirection_of_long_separation
    (fun n ↦ by have := hk n; omega) hK j hNear hFar
  have h := tendsto_ringWindowPhysicalScaledLogEdgePair_near_origin_of_referenceLimit
    m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount left i j
    (show |(0:ℝ)| ≤ 1 by norm_num) (by simpa only [mul_zero] using hRef)
  rwa [gaussianPairFromSum_zero] at h

end NHBandPoisson
