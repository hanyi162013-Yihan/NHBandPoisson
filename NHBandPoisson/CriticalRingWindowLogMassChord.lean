module

public import NHBandPoisson.CriticalRingEigenlinePrefixLimit
public import NHBandPoisson.CriticalRingWindowLogEdgeLaw

/-! A growing log-mass chord in a physical near-origin eigenvector
has a centered Gaussian limit of variance 3/2 in total variation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

def ringScaledLogMassChord {L : ℕ} (W : ℝ) (i j : Fin L) (x : Fin L → ℝ) : ℝ :=
  (Real.sqrt W/Real.sqrt (j.val:ℝ))*(Real.log (x (i+j))-Real.log (x i))

theorem measurable_ringScaledLogMassChord {L : ℕ} (W : ℝ) (i j : Fin L) :
    Measurable (ringScaledLogMassChord W i j) :=
  ((Real.measurable_log.comp (measurable_pi_apply _)).sub
    (Real.measurable_log.comp (measurable_pi_apply _))).const_mul _

theorem ae_rightPointwiseEigenlineKernel_scaledLogMassChord_eq_prefix
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (j : Fin (k+1)) :
    ringScaledLogMassChord ((m+2:ℕ):ℝ) 0 j ∘ scaledPhysicalBlockMass (W := m+2)
      =ᵐ[rightPointwiseEigenlineKernel (m+1) k z]
    ringScaledPrefixLogIncrement ((m+2:ℕ):ℝ) j ∘ (pinnedIncrementEquiv k ∘ markedLogMassProfile) := by
  let W : ℝ := (m+2:ℕ)
  let κ := rightPointwiseEigenlineKernel (m+1) k z
  let T (P : BandMatrix (m+2) (k+1)) := pinnedIncrementEquiv k (markedLogMassProfile P)
  let F := ringScaledPrefixLogIncrement W j
  let G := ringScaledLogMassChord W (0:Fin (k+1)) j ∘ scaledPhysicalBlockMass (W := m+2)
  have hAE : ∀ᵐ P ∂κ, ∀ i : Fin (k+1), ringScaledLogMassEdge W i (scaledPhysicalBlockMass P) =
      ringScaledLogIncrementCoordinate W i (T P) :=
    ae_all_iff.mpr fun i ↦ ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment_at m k hk z i
  change G =ᵐ[κ] F ∘ T
  filter_upwards [hAE] with P hP
  let x := scaledPhysicalBlockMass P
  let y (i : Fin (k+1)) := Real.log (x i)
  have hC : Real.sqrt W ≠ 0 := (Real.sqrt_pos.mpr (by dsimp [W]; positivity)).ne'
  have hE (i : Fin (k+1)) : (T P).val i = logMassIncrements y i :=
    (mul_left_cancel₀ hC (hP i)).symm
  change ringScaledLogMassChord W 0 j x = Real.sqrt W*ringNormalizedPrefixEval j (T P)
  rw [ringNormalizedPrefixEval_apply]
  simp_rw [hE,sum_prefixBonds_logMassIncrements,ringScaledLogMassChord,zero_add]
  change (Real.sqrt W/Real.sqrt (j.val:ℝ))*(y j-y 0) =
    Real.sqrt W*((Real.sqrt (j.val:ℝ))⁻¹*(y j-y 0))
  rw [div_eq_mul_inv,mul_assoc]

theorem rightPointwiseEigenlineKernel_map_scaledLogMassChord (m k : ℕ) (hk : 4 ≤ k+1)
    (z : ℂ) (j : Fin (k+1)) :
    (rightPointwiseEigenlineKernel (m+1) k z).map
      (ringScaledLogMassChord ((m+2:ℕ):ℝ) 0 j ∘ scaledPhysicalBlockMass (W := m+2)) =
      (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1))).map
        (ringScaledPrefixLogIncrement ((m+2:ℕ):ℝ) j) := by
  let W : ℝ := (m+2:ℕ)
  let κ := rightPointwiseEigenlineKernel (m+1) k z
  let T (P : BandMatrix (m+2) (k+1)) := pinnedIncrementEquiv k (markedLogMassProfile P)
  let F := ringScaledPrefixLogIncrement W j
  let G := ringScaledLogMassChord W (0:Fin (k+1)) j ∘ scaledPhysicalBlockMass (W := m+2)
  have hT : Measurable T := (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  have hF : Measurable F := (continuous_ringScaledPrefixLogIncrement _ _).measurable
  change κ.map G = (κ.map T).map F
  rw [Measure.map_map hF hT,Measure.map_congr
    (ae_rightPointwiseEigenlineKernel_scaledLogMassChord_eq_prefix m k hk z j)]
  rfl

theorem ringWindowPhysicalBlockMassProbability_map_scaledLogMassChord_eq_base
    (W L : ℕ) [NeZero L] (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) (i j : Fin L) :
    (ringWindowPhysicalBlockMassProbability W L left U).map (ringScaledLogMassChord (W:ℝ) i j) =
      (ringWindowPhysicalBlockMassProbability W L left U).map (ringScaledLogMassChord (W:ℝ) 0 j) := by
  let P := ringWindowPhysicalBlockMassProbability W L left U
  let T := cyclicBlockMassShift i
  let G := ringScaledLogMassChord (W:ℝ) (0:Fin L) j
  let F := ringScaledLogMassChord (W:ℝ) i j
  have hEq : G ∘ T = F := by
    funext x
    unfold F G T ringScaledLogMassChord cyclicBlockMassShift
    simp only [Function.comp_apply,zero_add,add_comm j i]
  have hMap : (P : Measure (Fin L → ℝ)).map T = P := congrArg ProbabilityMeasure.toMeasure
    (ringWindowPhysicalBlockMassProbability_map_shift i left hU (W := W))
  apply ProbabilityMeasure.toMeasure_injective
  change (P : Measure (Fin L → ℝ)).map F = (P : Measure (Fin L → ℝ)).map G
  rw [← hEq,← Measure.map_map (measurable_ringScaledLogMassChord _ _ _) (measurable_cyclicBlockMassShift i),hMap]

set_option maxHeartbeats 10500000 in
theorem tendsto_tvDist_ringWindowPhysicalScaledLogMassChord_near_origin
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
    (left : ℕ → Bool) (i j : ∀ n, Fin (k n+1)) (hj : ∀ n, 0 < (j n).val)
    (hArc : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((j n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      tvDist (((ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)).map
        (ringScaledLogMassChord ((m n+2:ℕ):ℝ) (i n) (j n))) : Measure ℝ)
        (gaussianReal 0 (3/2:ℝ).toNNReal)) atTop (𝓝 0) := by
  let γ := gaussianReal 0 (3/2:ℝ).toNNReal
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let F (n : ℕ) := scaledPhysicalBlockMass (W := m n+2) (L := k n+1)
  let E (n : ℕ) := ringScaledLogMassChord ((m n+2:ℕ):ℝ) 0 (j n)
  let D (n : ℕ) (z : ℂ) := tvDist ((rightPointwiseEigenlineKernel (m n+1) (k n) z).map (E n ∘ F n)) γ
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
      refine hE.congr' ?_
      filter_upwards [heq] with n hn
      rw [hn]
    have h := tendsto_tvDist_rightEigenlineScaledPrefixLogIncrement_near_origin_of_sublinear
      m k x hk hWidth hx hA₀ hA hLower hUpper hE' j hj hArc hRate
    refine h.congr' ?_
    filter_upwards [heq] with n hn
    rw [← hn]
    unfold D E F
    rw [rightPointwiseEigenlineKernel_map_scaledLogMassChord _ _ (hk n)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hUnif := eventually_forall_mem_of_tendsto_along_selections S hS D 0 hAll
    (Metric.ball 0 (ε/2)) (Metric.ball_mem_nhds 0 (half_pos hε))
  filter_upwards [hUnif,hCount] with n hn hPos
  rw [Real.dist_eq,sub_zero,abs_of_nonneg tvDist_nonneg,
    ringWindowPhysicalBlockMassProbability_map_scaledLogMassChord_eq_base _ _ _ (hU n)]
  have hF : Measurable (F n) := measurable_scaledPhysicalBlockMass _ _
  have hE : Measurable (E n) := measurable_ringScaledLogMassChord _ _ _
  let Q : ProbabilityMeasure ℝ := ⟨γ,inferInstance⟩
  change tvDist ((ringWindowMarkProbability 0 (left n) (U n) (F n)).map (E n) : Measure ℝ) (Q : Measure ℝ) < ε
  rw [ringWindowMarkProbability_map _ _ _ hF hE]
  refine (tvDist_ringWindowMarkProbability_le_of_uniform_rightKernel (hk n)
    (E n 0) (left n) (hU n) hPos (hSub n) (hE.comp hF) Q (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  intro z hz
  have h := Metric.mem_ball.mp (hn z hz)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg tvDist_nonneg] at h
  exact h.le

end NHBandPoisson
