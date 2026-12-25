module

public import NHBandPoisson.RingLinearFunctionalMarkedGaussianRefresh
public import NHBandPoisson.CriticalRingClippedProfileLogMassChord
public import NHBandPoisson.CriticalRingWindowArcLogMassChordVector

/-! The normalized log chords of moving arcs and the clipped full mass
profile satisfy the Gaussian coordinate refresh estimates. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology Matrix

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)
local notation "σ" => Real.toNNReal (3/2:ℝ)

variable {ι : Type*} [Fintype ι]

def ringPathScaledArcLogMassChordVector (k : ℕ) (W : ℝ) (s j : ι → Fin (k+1)) (f : Path) :
    EuclideanSpace ℝ ι :=
  ringPhysicalScaledArcLogMassChordVector W s j (fun a ↦ f (quadraticRingSiteTime a))

theorem measurable_ringPathScaledArcLogMassChordVector (k : ℕ) (W : ℝ) (s j : ι → Fin (k+1)) :
    Measurable (ringPathScaledArcLogMassChordVector k W s j) :=
  (measurable_ringPhysicalScaledArcLogMassChordVector _ _ _).comp
    (Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (quadraticRingSiteTime i))

def mesoscopicArcNormalizedRegression (t : ι → ℝ) (O : Matrix ι ι ℝ) (i a : ι) : ℝ :=
  normalizedMesoscopicArcCovariance t O i a/(3/2)

set_option maxHeartbeats 12600000 in
theorem tendsto_integral_rightKernel_clippedProfile_arcLogMassChordVector_refreshError_zero [DecidableEq ι]
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (hBlock : Tendsto b atTop atTop)
    (hRate : Tendsto (fun n ↦ (b n:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (s j : ∀ n, ι → Fin (k n+1)) (hj : ∀ n a, 0 < (j n a).val) (hShort : ∀ n a, (j n a).val ≤ b n)
    (t : ι → ℝ) (ht : ∀ a, 0 < t a)
    (hTime : ∀ a, Tendsto (fun n ↦ ((j n a).val:ℝ)/(b n:ℝ)) atTop (𝓝 (t a)))
    (O : Matrix ι ι ℝ)
    (hOverlap : ∀ i a, Tendsto (fun n ↦
      ((ringArcBonds (s n i) (j n i) ∩ ringArcBonds (s n a) (j n a)).card:ℝ)/(b n:ℝ))
        atTop (𝓝 (O i a))) (i : ι)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    {H : Path × EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H) (hHB : ∀ p, |H p| ≤ B) :
    Tendsto (fun n ↦
      let κ := rightPointwiseEigenlineKernel (m n+1) (k n) (z n)
      let F := markedRingScaledBlockMassReadout (W := m n+2) (k n)
      let X := ringPathScaledArcLogMassChordVector (k n) ((m n+2:ℕ):ℝ) (s n) (j n)
      ∫ P, markedGaussianCoordinateRefreshTest σ i (mesoscopicArcNormalizedRegression t O i) H
        (clipRingMassPath M (F P),X (F P)) ∂κ) atTop (𝓝 0) := by
  obtain ⟨v,hV,hNorm,_,hCov,hTV⟩ := exists_rightEigenlineArcVectorGaussianSplits_near_origin
    m k z hk hWidth hBulk hA₀ hA hLower hUpper hEnergy b hb hBlock hRate s j hj hShort t ht hTime O hOverlap
  let L (n : ℕ) := k n+1
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let c (n : ℕ) := Real.sqrt (W n)
  let D (n : ℕ) (a : ι) := ringNormalizedArcEval (s n a) (j n a)
  let a := mesoscopicArcNormalizedRegression t O i
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hc (n : ℕ) : 0 < c n := Real.sqrt_pos.mpr (hW n)
  have hO : O i i = t i := by
    apply tendsto_nhds_unique (hOverlap i i)
    simpa only [Finset.inter_self,card_ringArcBonds] using hTime i
  have hDiag := hCov i i
  rw [normalizedMesoscopicArcCovariance_diag t O i (ht i) hO] at hDiag
  have hReg (p : ι) : Tendsto (fun n ↦ D n p (v i n)/D n i (v i n)) atTop (𝓝 (a p)) :=
    (hCov i p).div hDiag (by norm_num)
  have hSize : Tendsto (fun n ↦ (∑ a, |(v i n).val a|)/(c n*D n i (v i n))) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp
      hRate).const_mul 36
    rw [Real.sqrt_zero,mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mul_pos (hc n) (hV i n)).le) ?_ h
    filter_upwards [hDiag.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 3/2))] with n hn
    have hNm : (∑ a, |(v i n).val a|) ≤ 18*Real.sqrt (b n:ℝ) := (hNorm i n).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hShort n i))) (by norm_num))
    have hBound : (∑ a, |(v i n).val a|) ≤ (36*Real.sqrt (b n:ℝ))*D n i (v i n) := by
      refine hNm.trans ?_
      have h₁ := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ 36*Real.sqrt (b n:ℝ) by positivity)
      change (36*Real.sqrt (b n:ℝ))*(1/2) ≤ _ at h₁
      convert h₁ using 1
      ring
    rw [mul_comm (c n) (D n i (v i n)),← div_div]
    refine (div_le_div_of_nonneg_right ((div_le_iff₀ (hV i n)).2 hBound) (hc n).le).trans_eq ?_
    change 36*Real.sqrt (b n:ℝ)/Real.sqrt (W n) = 36*Real.sqrt ((b n:ℝ)/W n)
    rw [Real.sqrt_div (Nat.cast_nonneg _),mul_div_assoc]
  have h := tendsto_clippedProfileLinearFunctionalVector_refreshError_zero
    L (fun n ↦ Nat.succ_pos (k n)) W hW (fun n ↦ rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n))
    D i (v i) (hV i) σ a hReg hSize (hTV i) hM hB hH hHB
  refine h.congr fun n ↦ ?_
  let T (P : BandMatrix (m n+2) (k n+1)) := pinnedIncrementEquiv (k n) (markedLogMassProfile P)
  let F := markedRingScaledBlockMassReadout (W := m n+2) (k n)
  let X := ringPathScaledArcLogMassChordVector (k n) (W n) (s n) (j n)
  let Z := ringScaledArcLogIncrementVector (W n) (s n) (j n)
  let P := rightPointwiseEigenlineKernel (m n+1) (k n) (z n)
  let G := markedGaussianCoordinateRefreshTest σ i a H
  let V (y : RingIncrements (k n+1)) :=
    G (clipRingMassPath M (ringScaledBlockMassReadout (k n+1) (W n) y),Z y)
  have hT : Measurable T := (pinnedIncrementEquiv (k n)).continuous.measurable.comp measurable_markedLogMassProfile
  have hV' : Measurable V := (measurable_markedGaussianCoordinateRefreshTest _ _ _ hH.continuous.measurable).comp
    (((lipschitzWith_clipRingMassPath M).continuous.measurable.comp
      (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).measurable).prodMk
        (continuous_ringScaledArcLogIncrementVector _ _ _).measurable)
  change (∫ y, V y ∂P.map T) = ∫ M', G (clipRingMassPath M (F M'),X (F M')) ∂P
  rw [integral_map hT.aemeasurable hV'.aestronglyMeasurable]
  have hz : ‖z n‖ ≤ 1 := by nlinarith only [hBulk n,sq_nonneg (‖z n‖-1)]
  have hAE : ∀ᵐ M' ∂P, ∀ a', ringScaledLogMassChord (W n) (s n a') (j n a') (scaledPhysicalBlockMass M') =
      (Real.sqrt (W n))*ringNormalizedArcEval (s n a') (j n a') (T M') :=
    ae_all_iff.mpr fun a' ↦ ae_rightPointwiseEigenlineKernel_scaledLogMassChord_eq_arc
      (m n) (k n) (hk n) (z n) (s n a') (j n a')
  apply integral_congr_ae
  filter_upwards [hAE,ae_rightKernel_scaledMassReadout_at_site (m n) (k n) (hk n) (z n) hz]
    with M' hM' hGrid
  have hZX : X (F M') = Z (T M') := by
    change ringPhysicalScaledArcLogMassChordVector (W n) (s n) (j n)
      (fun a ↦ F M' (quadraticRingSiteTime a)) = _
    rw [show (fun a ↦ F M' (quadraticRingSiteTime a)) = scaledPhysicalBlockMass M' from funext hGrid]
    exact congrArg (WithLp.toLp 2) (funext hM')
  rw [hZX]
  rfl

end NHBandPoisson
