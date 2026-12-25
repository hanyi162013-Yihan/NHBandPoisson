module

public import NHBandPoisson.OriginJacobianSlope
public import NHBandPoisson.PointwiseProfileLaw
public import NHBandPoisson.PinnedRingGibbsLogSquaredWidthLimit

/-! The exact conditional profile law at zero energy in cyclic coordinates. -/

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology ENNReal

namespace NHBandPoisson

/-- Logarithm of the exact Jacobian correction at zero energy. -/
def originRingLogPrefactor (m n : ℕ) (y : RingIncrements (n + 1)) : ℝ :=
  Real.log (ringJacobianPrefactor m n 0 y).toReal

theorem measurable_originRingLogPrefactor (m n : ℕ) :
    Measurable (originRingLogPrefactor m n) :=
  Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor m n 0))

theorem ringProfileWeight_zero_eq_gibbsWeight (m n : ℕ) (hn : 3 ≤ n + 1)
    (y : RingIncrements (n + 1)) :
    ringProfileWeight m n 0 y = gibbsWeight 0 (m + 2 : ℕ) (originRingLogPrefactor m n) y := by
  obtain ⟨hp, hf⟩ := ringJacobianPrefactor_pos_ne_top m n hn 0 (by simp) y
  have href : ENNReal.ofReal (Real.exp (originRingLogPrefactor m n y)) = ringJacobianPrefactor m n 0 y := by
    rw [originRingLogPrefactor, Real.exp_log (ENNReal.toReal_pos hp.ne' hf), ENNReal.ofReal_toReal hf]
  rw [ringProfileWeight, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), gibbsWeight, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, href]

/-- The conditional profile law with the pinned site replaced by cyclic increments. -/
def pointwisePinnedIncrementProbabilityLaw (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ) :
    ProbabilityMeasure (RingIncrements (n + 1)) :=
  ProbabilityMeasure.map
    ⟨pinnedLogProfileLaw (m + 1) n z, isProbabilityMeasure_pinnedLogProfileLaw (m + 1) n hn z⟩
    (pinnedIncrementEquiv n)

theorem pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy (m n : ℕ) (hn : 4 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (q : ℝ) {H : RingIncrements (n + 1) → ℝ} (hH : Measurable H)
    (hg : ∀ y, ringProfileWeight m n z y = gibbsWeight q (m + 2 : ℕ) H y)
    (hFin : (∫⁻ y, gibbsWeight q (m + 2 : ℕ) H y ∂pinnedIncrementMeasure n) ≠ ∞) :
    pointwisePinnedIncrementProbabilityLaw m n hn z =
      pinnedRingGibbsProbabilityLaw n q (m + 2 : ℕ) H hFin := by
  let e := pinnedIncrementEquiv n
  let G := gibbsWeight q (m + 2 : ℕ) H
  let P := pointwisePinnedIncrementProbabilityLaw m n hn z
  let c := profileSpectralWeight m n z
  let Z := pinnedProfilePartition (m + 1) n z
  let M : FiniteMeasure (RingIncrements (n + 1)) := ⟨(pinnedIncrementMeasure n).withDensity G,
    isFiniteMeasure_withDensity hFin⟩
  have hm : Measurable G := measurable_gibbsWeight _ _ hH
  have he : MeasurePreserving e (volume : Measure (Fin n → ℝ)) (pinnedIncrementMeasure n) :=
    ⟨e.continuous.measurable, rfl⟩
  have hZ : densityPartition volume (logProfileWeightWidth (m + 1) n) z ≠ 0 :=
    (pinnedProfilePartition_pos (m + 1) n (by omega) z hz).ne'
  have hweight : (fun x : Fin n → ℝ ↦ logProfileWeightWidth (m + 1) n (z, x)) =
      fun x ↦ c * G (e x) := by
    funext x
    change logProfileWeight m n (z, x) = c * gibbsWeight q (m + 2 : ℕ) H (e x)
    rw [logProfileWeight_eq_ringProfileWeight, hg (e x)]
  change P = M.normalize
  symm
  apply normalize_eq_of_probability_smul M P (c := Z⁻¹ * c)
  change (pinnedLogProfileLaw (m + 1) n z).map e = _
  rw [pinnedLogProfileLaw, normalizedDensityMeasure, ite_eq_right hZ, hweight]
  change (Z⁻¹ • (volume : Measure (Fin n → ℝ)).withDensity (c • (G ∘ e))).map e = _
  rw [withDensity_smul c (hm.comp he.measurable), Measure.map_smul _ he.measurable.aemeasurable,
    Measure.map_smul _ he.measurable.aemeasurable, map_withDensity_comp_of_measurePreserving he hm, smul_smul]
  rfl

theorem pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight (m n : ℕ) (hn : 4 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) {H : RingIncrements (n + 1) → ℝ} (hH : Measurable H)
    (hg : ∀ y, ringProfileWeight m n z y = gibbsWeight 0 (m + 2 : ℕ) H y)
    (hFin : (∫⁻ y, gibbsWeight 0 (m + 2 : ℕ) H y ∂pinnedIncrementMeasure n) ≠ ∞) :
    pointwisePinnedIncrementProbabilityLaw m n hn z =
      pinnedRingGibbsProbabilityLaw n 0 (m + 2 : ℕ) H hFin :=
  pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy m n hn z hz 0 hH hg hFin

def originPinnedIncrementProbabilityLaw (m n : ℕ) (hn : 4 ≤ n + 1) :
    ProbabilityMeasure (RingIncrements (n + 1)) :=
  pointwisePinnedIncrementProbabilityLaw m n hn 0

theorem originPinnedIncrementProbabilityLaw_eq_gibbs (m n : ℕ) (hn : 4 ≤ n + 1)
    (hFin : (∫⁻ y, gibbsWeight 0 (m + 2 : ℕ) (originRingLogPrefactor m n) y ∂pinnedIncrementMeasure n) ≠ ∞) :
    originPinnedIncrementProbabilityLaw m n hn =
      pinnedRingGibbsProbabilityLaw n 0 (m + 2 : ℕ) (originRingLogPrefactor m n) hFin :=
  pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight m n hn 0 (by simp)
    (measurable_originRingLogPrefactor m n) (ringProfileWeight_zero_eq_gibbsWeight m n (by omega)) hFin

theorem tendsto_originPinnedIncrement_tvDist_quadratic_zero
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (originPinnedIncrementProbabilityLaw (m n) (k n) (hk n) : Measure (RingIncrements (k n + 1)))
      (quadraticRingGaussianIncrementLaw 0 (m n + 2 : ℕ) (k n) : Measure (RingIncrements (k n + 1)))) atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n + 2 : ℕ)
  let H (n : ℕ) := originRingLogPrefactor (m n) (k n)
  have hW₁ (n : ℕ) : (65 : ℝ) ≤ W n := by
    unfold W
    exact_mod_cast hW n
  have hGap (n : ℕ) : (32 : ℝ) < W n / 2 := by linarith only [hW₁ n]
  have hH (n : ℕ) : Measurable (H n) := measurable_originRingLogPrefactor _ _
  have hLip (n : ℕ) := log_ringJacobianPrefactor_zero_sub_le (m n) (k n) (by have := hk n; omega)
  let hFin (n : ℕ) := gibbsWeight_lintegral_ne_top (k n) (le_refl (0 : ℝ)) (by norm_num)
    (by linarith only [hW₁ n] : 0 ≤ W n) (hGap n) (hH n) (hLip n)
  refine (tendsto_tvDist_pinnedRingGibbsProbabilityLaw_zero_of_logSquaredWidth
    (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 32) k (fun n ↦ by have := hk n; omega) W
    (fun n ↦ Real.exp_one_lt_three.le.trans (by linarith only [hW₁ n]))
    hWidth hGap H hH hLip hFin hScale).congr ?_
  intro n
  rw [originPinnedIncrementProbabilityLaw_eq_gibbs _ _ (hk n) (hFin n)]

/-- At the origin, the true interpolated log-mass profile has a Brownian bridge limit
in the uniform topology when the length times the squared log-width is small
relative to the width. The covariance coefficient is three halves. -/
theorem tendsto_originPinnedIncrementInterpolatedPathLaw
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n + 1) (hK : Tendsto k atTop atTop)
    (hW : ∀ n, 65 ≤ m n + 2)
    (hWidth : Tendsto (fun n ↦ ((m n + 2 : ℕ) : ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) *
      (Real.log ((m n + 2 : ℕ) : ℝ)) ^ 2 / ((m n + 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (originPinnedIncrementProbabilityLaw (m n) (k n) (hk n)).map
      (ringIncrementPathReadout (k n + 1) (Real.sqrt (((m n + 2 : ℕ) : ℝ) / ((k n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one)) :=
  tendsto_ringIncrementPathReadout_of_totalVariation le_rfl zero_lt_one k hK
    (fun n ↦ ((m n + 2 : ℕ) : ℝ)) (fun n ↦ by positivity) _
    (tendsto_originPinnedIncrement_tvDist_quadratic_zero m k hk hW hWidth hScale)

end NHBandPoisson
