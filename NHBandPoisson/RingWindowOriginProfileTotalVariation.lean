module

public import NHBandPoisson.RingProfileSpectralContinuity
public import NHBandPoisson.CriticalRingExpectedMassProfileLimit
public import NHBandPoisson.RingWindowMarkTotalVariation
public import NHBandPoisson.MeasureTotalVariationMapProduct

/-! Sufficiently small spectral windows recover the exact conditional
origin law in total variation, including its measurable profile marks. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tvDist_ringWindowIncrementMarkProbability_le_of_uniformOriginBound
    {Y : Type*} [MeasurableSpace Y] {m k : ℕ} (hk : 4 ≤ k+1)
    (y₀ : Y) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hPos : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    {r : ℝ} (hSub : ∀ z ∈ U, ‖z‖ ≤ r)
    {F : RingIncrements (k+1) → Y} (hF : Measurable F) {ε : ℝ} (hε : 0 ≤ ε)
    (hUniform : ∀ z : ℂ, ‖z‖ ≤ r →
      tvDist (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1)))
        (rightEigenlineIncrementLaw m k hk 0 : Measure (RingIncrements (k+1))) ≤ ε) :
    tvDist (ringWindowMarkProbability (W := m+2) y₀ left U (F ∘ pinnedIncrementEquiv k ∘ markedLogMassProfile) : Measure Y)
      ((rightEigenlineIncrementLaw m k hk 0).map F : Measure Y) ≤ ε := by
  let T := pinnedIncrementEquiv k ∘ markedLogMassProfile (W := m+2) (k := k)
  have hT : Measurable T := (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  apply tvDist_ringWindowMarkProbability_le_of_uniform_rightKernel hk y₀ left hU hPos hSub (hF.comp hT) _ hε
  intro z hz
  rw [← Measure.map_map hF hT]
  exact (tvDist_map_le_of_measurable (rightEigenlineIncrementLaw m k hk z : Measure _)
    (rightEigenlineIncrementLaw m k hk 0 : Measure _) hF).trans (hUniform z hz)

theorem expectedSpectrum_matrixLaw_real_ball_pos {W L : ℕ} (hW : 0 < W) (hL : 0 < L)
    (z : ℂ) {r : ℝ} (hr : 0 < r) : 0 < (expectedSpectrum (matrixLaw W L)).real (ball z r) := by
  have hD (w : ℂ) : 0 < finiteRingDensity W L w := by
    unfold finiteRingDensity
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (gaussianSpectrumDensity_pos _ hW hL (traceShiftVariance_pos hW hL) w).ne')
  have hM : Measurable (finiteRingDensity W L) :=
    (measurable_gaussianSpectrumDensity _ _).const_mul _
  have hS : Function.support (finiteRingDensity W L) = univ := by
    ext w
    simp [Function.mem_support,(hD w).ne']
  have hI : 0 < ∫⁻ w in ball z r, finiteRingDensity W L w := by
    apply (lintegral_pos_iff_support hM).mpr
    rw [hS,Measure.restrict_apply_univ]
    exact isOpen_ball.measure_pos volume ⟨z,mem_ball_self hr⟩
  rw [measureReal_def]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [expectedSpectrum_matrixLaw_apply hW hL measurableSet_ball]
  exact (ENNReal.mul_pos (by exact_mod_cast (Nat.mul_pos hW hL).ne') hI.ne').ne'

set_option maxHeartbeats 7000000 in
theorem exists_origin_spectral_radii_with_totalVariation_bound
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n ∧ r n ≤ 1) ∧
      Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0) ∧
      ∀ n, ∀ z : ℂ, ‖z‖ ≤ r n →
        tvDist (rightEigenlineIncrementLaw (m n) (k n) (hk n) z : Measure (RingIncrements (k n+1)))
          (rightEigenlineIncrementLaw (m n) (k n) (hk n) 0 : Measure (RingIncrements (k n+1))) ≤
            1/((n+1:ℕ):ℝ) := by
  let L (n : ℕ) : ℝ := (k n+1:ℕ)
  let e (n : ℕ) := 1/((n+1:ℕ):ℝ)
  let g (n : ℕ) := e n/L n
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hL (n : ℕ) : 1 ≤ L n := by dsimp [L]; exact_mod_cast Nat.succ_pos _
  have hL₀ (n : ℕ) : 0 < L n := zero_lt_one.trans_le (hL n)
  have hg (n : ℕ) : 0 < g n := div_pos (he n) (hL₀ n)
  have hBound (n : ℕ) : g n ≤ 1 := (div_le_self (he n).le (hL n)).trans
    (by dsimp [e]; exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity))
  have hOne (n : ℕ) : ∃ r > 0, r ≤ g n ∧
      ∀ z : ℂ, ‖z‖ ≤ r →
        tvDist (rightEigenlineIncrementLaw (m n) (k n) (hk n) z : Measure (RingIncrements (k n+1)))
          (rightEigenlineIncrementLaw (m n) (k n) (hk n) 0 : Measure (RingIncrements (k n+1))) ≤ e n := by
    obtain ⟨d,hd,hD⟩ := exists_rightEigenlineIncrementLaw_spectral_tv_bound (m n) (k n) (hk n)
      0 (by simp) (he n)
    refine ⟨min d (g n),lt_min hd (hg n),min_le_right _ _,fun z hz ↦ ?_⟩
    apply hD z (hz.trans ((min_le_right _ _).trans (hBound n)))
    rw [dist_zero_right]
    exact hz.trans (min_le_left _ _)
  choose r hr hrg hTV using hOne
  refine ⟨r,fun n ↦ ⟨hr n,(hrg n).trans (hBound n)⟩,?_,hTV⟩
  have hE : Tendsto e atTop (𝓝 0) := by
    simpa only [e,Nat.cast_add,Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hE₂ : Tendsto (fun n ↦ (e n)^2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using hE.pow 2
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hE₂
  change L n*(r n)^2 ≤ (e n)^2
  have hP := pow_le_pow_left₀ (hr n).le (hrg n) 2
  calc
    _ ≤ L n*(g n)^2 := mul_le_mul_of_nonneg_left hP (hL₀ n).le
    _ = (e n)^2/L n := by dsimp [g]; field_simp [(hL₀ n).ne']
    _ ≤ _ := div_le_self (sq_nonneg _) (hL n)

def originRingScaledMassProfileProbability (m k : ℕ) (hk : 4 ≤ k+1) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  (rightEigenlineIncrementLaw m k hk 0).map (ringScaledBlockMassReadout (k+1) ((m+2:ℕ):ℝ))

set_option maxHeartbeats 8000000 in
theorem exists_origin_window_radii_with_massProfile_totalVariation
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n ∧ r n ≤ 1) ∧
      Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0) ∧
      (∀ (U : ℕ → Set ℂ), (∀ n, MeasurableSet (U n)) → (∀ n z, z ∈ U n → ‖z‖ ≤ r n) →
        (∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) →
        ∀ left : ℕ → Bool, Tendsto (fun n ↦ tvDist
          (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure C(unitInterval, ℝ))
          (originRingScaledMassProfileProbability (m n) (k n) (hk n) : Measure C(unitInterval, ℝ)))
          atTop (𝓝 0)) ∧
      ∀ n, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball (0:ℂ) (r n)) := by
  obtain ⟨r,hr,hRate,hTV⟩ := exists_origin_spectral_radii_with_totalVariation_bound m k hk
  refine ⟨r,hr,hRate,?_,fun n ↦ expectedSpectrum_matrixLaw_real_ball_pos
    (by omega : 0 < m n+2) (Nat.succ_pos (k n)) 0 (hr n).1⟩
  intro U hU hSub hCount left
  have hE : Tendsto (fun n : ℕ ↦ 1/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hE
  filter_upwards [hCount] with n hPos
  let W : ℝ := (m n+2:ℕ)
  let F := ringScaledBlockMassReadout (k n+1) W
  let y₀ := ringScaledBlockMassPath (k n+1) (Real.sqrt (((k n+1:ℕ):ℝ)/W)) 0
  have hF : Measurable F := (continuous_ringScaledBlockMassReadout (Nat.succ_pos _) _).measurable
  exact tvDist_ringWindowIncrementMarkProbability_le_of_uniformOriginBound (hk n) y₀ (left n)
    (hU n) hPos (hSub n) hF (by positivity) (hTV n)

end NHBandPoisson
