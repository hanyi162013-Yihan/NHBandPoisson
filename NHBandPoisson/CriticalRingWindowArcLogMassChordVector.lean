module

public import NHBandPoisson.CriticalRingEigenlineArcVector
public import NHBandPoisson.CriticalRingWindowLogMassChord
public import NHBandPoisson.RingWindowBlockMassReadoutLimit

/-! The Gaussian overlap law transfers to joint physical log-mass
chords with arbitrary starting sites in the ring. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

theorem ae_rightPointwiseEigenlineKernel_scaledLogMassChord_eq_arc
    (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (s j : Fin (k+1)) :
    ringScaledLogMassChord ((m+2:ℕ):ℝ) s j ∘ scaledPhysicalBlockMass (W := m+2)
      =ᵐ[rightPointwiseEigenlineKernel (m+1) k z]
    (fun y ↦ Real.sqrt ((m+2:ℕ):ℝ)*ringNormalizedArcEval s j y) ∘
      (pinnedIncrementEquiv k ∘ markedLogMassProfile) := by
  let W : ℝ := (m+2:ℕ)
  let κ := rightPointwiseEigenlineKernel (m+1) k z
  let T (P : BandMatrix (m+2) (k+1)) := pinnedIncrementEquiv k (markedLogMassProfile P)
  have hAE : ∀ᵐ P ∂κ, ∀ i : Fin (k+1), ringScaledLogMassEdge W i (scaledPhysicalBlockMass P) =
      ringScaledLogIncrementCoordinate W i (T P) :=
    ae_all_iff.mpr fun i ↦ ae_rightPointwiseEigenlineKernel_scaledLogMassEdge_eq_increment_at m k hk z i
  filter_upwards [hAE] with P hP
  let x := scaledPhysicalBlockMass P
  let y (i : Fin (k+1)) := Real.log (x (i+s))
  have hC : Real.sqrt W ≠ 0 := (Real.sqrt_pos.mpr (by dsimp [W]; positivity)).ne'
  have hE (i : Fin (k+1)) : (ringIncrementCyclicShift s (T P)).val i = logMassIncrements y i := by
    have h := (mul_left_cancel₀ hC (hP (i+s))).symm
    change (T P).val (i+s) =
      Real.log (x (finRotate (k+1) (i+s)))-Real.log (x (i+s)) at h
    change (T P).val (i+s) =
      Real.log (x ((finRotate (k+1) i)+s))-Real.log (x (i+s))
    rw [h,finRotate_apply,finRotate_apply,add_right_comm i s 1]
  change ringScaledLogMassChord W s j x =
    Real.sqrt W*ringNormalizedPrefixEval j (ringIncrementCyclicShift s (T P))
  rw [ringNormalizedPrefixEval_apply]
  simp_rw [hE,sum_prefixBonds_logMassIncrements,ringScaledLogMassChord]
  change (Real.sqrt W/Real.sqrt (j.val:ℝ))*(Real.log (x (s+j))-Real.log (x s)) =
    Real.sqrt W*((Real.sqrt (j.val:ℝ))⁻¹*(Real.log (x (j+s))-Real.log (x (0+s))))
  rw [zero_add,add_comm j s,div_eq_mul_inv,mul_assoc]

def ringPhysicalScaledArcLogMassChordVector {L : ℕ} [NeZero L] (W : ℝ) (s j : ι → Fin L) (x : Fin L → ℝ) : E :=
  WithLp.toLp 2 (fun i ↦ ringScaledLogMassChord W (s i) (j i) x)

theorem measurable_ringPhysicalScaledArcLogMassChordVector {L : ℕ} [NeZero L] (W : ℝ) (s j : ι → Fin L) :
    Measurable (ringPhysicalScaledArcLogMassChordVector W s j) := by
  have h : Continuous (WithLp.toLp 2 : (ι → ℝ) → E) := PiLp.continuous_toLp 2 _
  exact h.measurable.comp (Measurable.of_eval fun i ↦ measurable_ringScaledLogMassChord W (s i) (j i))

theorem rightPointwiseEigenlineKernel_map_scaledArcLogMassChordVector (m k : ℕ) (hk : 4 ≤ k+1)
    (z : ℂ) (s j : ι → Fin (k+1)) :
    (rightPointwiseEigenlineKernel (m+1) k z).map
      (ringPhysicalScaledArcLogMassChordVector ((m+2:ℕ):ℝ) s j ∘ scaledPhysicalBlockMass (W := m+2)) =
      (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1))).map
        (ringScaledArcLogIncrementVector ((m+2:ℕ):ℝ) s j) := by
  let W := m+2
  let L := k+1
  let κ := rightPointwiseEigenlineKernel (m+1) k z
  let T (P : BandMatrix W L) := pinnedIncrementEquiv k (markedLogMassProfile P)
  let F := ringScaledArcLogIncrementVector (W:ℝ) s j
  let G := ringPhysicalScaledArcLogMassChordVector (W:ℝ) s j ∘ scaledPhysicalBlockMass (W := W)
  have hT : Measurable T := (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  have hF : Measurable F := (continuous_ringScaledArcLogIncrementVector _ _ _).measurable
  have hAE : ∀ᵐ M ∂κ, ∀ i,
      ringScaledLogMassChord (W:ℝ) (s i) (j i) (scaledPhysicalBlockMass M) =
        Real.sqrt (W:ℝ)*ringNormalizedArcEval (s i) (j i) (T M) :=
    ae_all_iff.mpr fun i ↦ ae_rightPointwiseEigenlineKernel_scaledLogMassChord_eq_arc m k hk z (s i) (j i)
  have hEq : G =ᵐ[κ] F ∘ T := by
    filter_upwards [hAE] with M hM
    exact congrArg (WithLp.toLp 2) (funext hM)
  change κ.map G = (κ.map T).map F
  rw [Measure.map_map hF hT,Measure.map_congr hEq]

set_option maxHeartbeats 10000000 in
theorem tendsto_ringWindowPhysicalScaledArcLogMassChordVector_near_origin
    [DecidableEq ι]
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
    (left : ℕ → Bool)
    (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (hBlock : Tendsto b atTop atTop)
    (hRate : Tendsto (fun n ↦ (b n:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (s j : ∀ n, ι → Fin (k n+1)) (hj : ∀ n i, 0 < (j n i).val) (hShort : ∀ n i, (j n i).val ≤ b n)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (hTime : ∀ i, Tendsto (fun n ↦ ((j n i).val:ℝ)/(b n:ℝ)) atTop (𝓝 (t i)))
    (O : Matrix ι ι ℝ)
    (hOverlap : ∀ i a, Tendsto (fun n ↦
      ((ringArcBonds (s n i) (j n i) ∩ ringArcBonds (s n a) (j n a)).card:ℝ)/(b n:ℝ))
        atTop (𝓝 (O i a))) :
    (normalizedMesoscopicArcCovariance t O).PosSemidef ∧
    Tendsto (fun n ↦ (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)).map
      (ringPhysicalScaledArcLogMassChordVector ((m n+2:ℕ):ℝ) (s n) (j n))) atTop
        (𝓝 (centeredMultivariateGaussianProbability (normalizedMesoscopicArcCovariance t O))) := by
  have hS := (tendsto_rightEigenlineScaledArcLogIncrementVector_near_origin
    m k (fun _ ↦ 0) hk hWidth (fun _ ↦ by norm_num) hA₀ hA hLower hUpper
    (by simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0)))
    b hb hBlock hRate s j hj hShort t ht hTime O hOverlap).1
  refine ⟨hS,?_⟩
  let F (n : ℕ) := ringPhysicalScaledArcLogMassChordVector ((m n+2:ℕ):ℝ) (s n) (j n)
  apply tendsto_ringWindowPhysicalBlockMass_readout_of_kernelTests
    m k hk r hr U hU hSub hCount left F (fun n ↦ measurable_ringPhysicalScaledArcLogMassChordVector _ _ _) _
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
  have h := (tendsto_rightEigenlineScaledArcLogIncrementVector_near_origin
    m k x hk hWidth hx hA₀ hA hLower hUpper hE' b hb hBlock hRate s j hj hShort t ht hTime O hOverlap).2
  have hTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h H
  apply hTest.congr'
  filter_upwards [heq] with n hn
  rw [← hn]
  let κ := rightPointwiseEigenlineKernel (m n+1) (k n) (x n)
  have hF : Measurable (F n ∘ scaledPhysicalBlockMass (W := m n+2)) :=
    (measurable_ringPhysicalScaledArcLogMassChordVector _ _ _).comp (measurable_scaledPhysicalBlockMass _ _)
  change _ = ∫ M, H ((F n ∘ scaledPhysicalBlockMass (W := m n+2)) M) ∂κ
  rw [← integral_map hF.aemeasurable H.continuous.measurable.aestronglyMeasurable]
  rw [show κ.map (F n ∘ scaledPhysicalBlockMass (W := m n+2)) = _ from
    rightPointwiseEigenlineKernel_map_scaledArcLogMassChordVector (m n) (k n) (hk n) (x n) (s n) (j n)]
  rfl

end NHBandPoisson
