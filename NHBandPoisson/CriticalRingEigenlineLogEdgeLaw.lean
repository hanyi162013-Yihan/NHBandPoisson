module

public import NHBandPoisson.CriticalRingEigenlineCoordinateLimit
public import NHBandPoisson.ProfileKernelPositiveMass
public import NHBandPoisson.RingWindowMassRotation
public import NHBandPoisson.UniformShrinkingEnergyEigenlineBridge

/-! The Gaussian single-coordinate limit is the law of the scaled
logarithmic ratio of the original physical block masses. The convergence
is uniform over spectral points in the near-origin windows. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def ringScaledLogMassEdge {L : ℕ} (W : ℝ) (j : Fin L) (x : Fin L → ℝ) : ℝ :=
  Real.sqrt W*(Real.log (x (finRotate L j))-Real.log (x j))

theorem measurable_ringScaledLogMassEdge {L : ℕ} (W : ℝ) (j : Fin L) :
    Measurable (ringScaledLogMassEdge W j) :=
  ((Real.measurable_log.comp (measurable_pi_apply _)).sub
    (Real.measurable_log.comp (measurable_pi_apply _))).const_mul _

def ringScaledLogIncrementCoordinate {L : ℕ} (W : ℝ) (j : Fin L) (y : RingIncrements L) : ℝ :=
  Real.sqrt W*y.val j

theorem measurable_ringScaledLogIncrementCoordinate {L : ℕ} (W : ℝ) (j : Fin L) :
    Measurable (ringScaledLogIncrementCoordinate W j) :=
  (((continuous_apply j).comp continuous_subtype_val).const_mul _).measurable

theorem ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment_at
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (j : Fin (k+1)) :
    ringScaledLogMassEdge ((m+2:ℕ):ℝ) j ∘ scaledPhysicalBlockMass (W := m+2)
      =ᵐ[rightPointwiseEigenlineKernel (m+1) k z]
    ringScaledLogIncrementCoordinate ((m+2:ℕ):ℝ) j ∘
      (pinnedIncrementEquiv k ∘ markedLogMassProfile) := by
  let W := m+2
  let L := k+1
  filter_upwards [ae_rightPointwiseEigenlineKernel_blockMass_pos (m+1) k hk z] with P hp
  let y := markedLogMassProfile P
  have hProfile (i : Fin L) : pinnedRealProfile y i =
      Real.log (markedBlockMass P i)-Real.log (markedBlockMass P 0) := by
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · rw [pinnedRealProfile_at_zero,sub_self]
    · rw [pinnedRealProfile_succ]
      rfl
  have hL : (L:ℝ) ≠ 0 := by dsimp [L]; positivity
  change Real.sqrt (W:ℝ)*(Real.log ((L:ℝ)*markedBlockMass P (finRotate L j))-
    Real.log ((L:ℝ)*markedBlockMass P j)) = Real.sqrt (W:ℝ)*(pinnedIncrementEquiv k y).val j
  rw [Real.log_mul hL (hp _).ne',Real.log_mul hL (hp _).ne',
    pinnedIncrementEquiv_val,logMassIncrements,hProfile,hProfile]
  ring

theorem ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) :
    ringScaledLogMassEdge ((m+2:ℕ):ℝ) (0:Fin (k+1)) ∘ scaledPhysicalBlockMass (W := m+2)
      =ᵐ[rightPointwiseEigenlineKernel (m+1) k z]
    ringScaledLogIncrementCoordinate ((m+2:ℕ):ℝ) 0 ∘
      (pinnedIncrementEquiv k ∘ markedLogMassProfile) :=
  ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment_at m k hk z 0

theorem rightPointwiseEigenlineKernel_map_scaledLogMassEdge (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) :
    (rightPointwiseEigenlineKernel (m+1) k z).map
      (ringScaledLogMassEdge ((m+2:ℕ):ℝ) (0:Fin (k+1)) ∘ scaledPhysicalBlockMass (W := m+2)) =
      (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1))).map
        (ringScaledLogIncrementCoordinate ((m+2:ℕ):ℝ) 0) := by
  let W := m+2
  let L := k+1
  let κ := rightPointwiseEigenlineKernel (m+1) k z
  let T (P : BandMatrix W L) := pinnedIncrementEquiv k (markedLogMassProfile P)
  let F := ringScaledLogIncrementCoordinate (W:ℝ) (0:Fin L)
  let G := ringScaledLogMassEdge (W:ℝ) (0:Fin L) ∘ scaledPhysicalBlockMass (W := W)
  have hT : Measurable T := (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  have hF : Measurable F := measurable_ringScaledLogIncrementCoordinate _ _
  have hEq : G =ᵐ[κ] F ∘ T := ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment m k hk z
  change κ.map G = (κ.map T).map F
  rw [Measure.map_map hF hT,Measure.map_congr hEq]

theorem tendsto_tvDist_rightEigenlineScaledLogEdge_near_origin_at
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) :
    Tendsto (fun n ↦ tvDist
      ((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1))).map
        (ringScaledLogIncrementCoordinate ((m n+2:ℕ):ℝ) (j n)))
      (gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal)) atTop (𝓝 0) := by
  obtain ⟨v,hV,_,_,_,h⟩ := exists_tendsto_tvDist_rightEigenlineCoordinateProduct_near_origin_at
    m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy j
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) h
  let W : ℝ := (m n+2:ℕ)
  let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1)))
  let T := ringCoordinateSplit (j n) (v n) (hV n).ne' (Real.sqrt W) (Real.sqrt_pos.mpr (by dsimp [W]; positivity)).ne'
  let μ := P.map T
  let γ := gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
  let F := ringScaledLogIncrementCoordinate W (j n)
  have hT := T.continuous.measurable
  have hP : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hP
  have hMap : μ.map Prod.fst = P.map F := Measure.map_map measurable_fst hT
  have hR : (γ.prod (μ.map Prod.snd)).map Prod.fst = γ := by
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hA := tvDist_map_le_of_measurable μ (γ.prod (μ.map Prod.snd)) measurable_fst
  rw [hMap,hR] at hA
  exact hA

theorem tendsto_tvDist_rightEigenlineScaledLogEdge_near_origin
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist
      ((rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) : Measure (RingIncrements (k n+1))).map
        (ringScaledLogIncrementCoordinate ((m n+2:ℕ):ℝ) 0))
      (gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal)) atTop (𝓝 0) :=
  tendsto_tvDist_rightEigenlineScaledLogEdge_near_origin_at m k z hk hK hWidth hBulk
    hA₀ hLower hUpper hEnergy (fun _ ↦ 0)

theorem eventually_uniform_tvDist_rightPointwiseScaledLogEdge_near_origin
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ r n →
      tvDist ((rightPointwiseEigenlineKernel (m n+1) (k n) z).map
        (ringScaledLogMassEdge ((m n+2:ℕ):ℝ) (0:Fin (k n+1)) ∘ scaledPhysicalBlockMass (W := m n+2)))
        (gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal) < ε := by
  let S (n : ℕ) := {z : ℂ | ‖z‖ ≤ r n}
  let D (n : ℕ) (z : ℂ) := tvDist
    ((rightEigenlineIncrementLaw (m n) (k n) (hk n) z : Measure (RingIncrements (k n+1))).map
      (ringScaledLogIncrementCoordinate ((m n+2:ℕ):ℝ) 0))
    (gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal)
  have hS (n : ℕ) : (S n).Nonempty := ⟨0,by change ‖(0:ℂ)‖ ≤ r n; simpa only [norm_zero] using hr n⟩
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
      · simp only [norm_zero]
        norm_num
    have heq : x =ᶠ[atTop] z := by
      filter_upwards [hq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1-1/2))] with n hn
      exact ite_eq_left (show ‖z n‖^2 ≤ 1-(1/2:ℝ) from hn.le)
    have hE' : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖x n‖^2) atTop (𝓝 0) := by
      apply hE.congr'
      filter_upwards [heq] with n hn
      rw [hn]
    have h := tendsto_tvDist_rightEigenlineScaledLogEdge_near_origin
      m k x hk hK hWidth hx hA₀ hLower hUpper hE'
    apply h.congr'
    filter_upwards [heq] with n hn
    dsimp [D]
    rw [hn]
  filter_upwards [eventually_forall_mem_of_tendsto_along_selections S hS D 0 hAll
    (Iio ε) (Iio_mem_nhds hε)] with n hn z hz
  rw [rightPointwiseEigenlineKernel_map_scaledLogMassEdge (m n) (k n) (hk n)]
  exact hn z hz

end NHBandPoisson
