module

public import NHBandPoisson.CriticalRingExpectedFourierSpectrum

/-! Uniform convergence of the trigonometric interpolation of the
finite expected power spectrum to the continuum covariance. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def ringWindowCovarianceFourierPath (W L : ℕ) (left : Bool) (U : Set ℂ) : C(UnitAddCircle, ℂ) :=
  ∑ j ∈ ringSignedFrequencies L, (ringWindowExpectedSignedMassPower W L left U j:ℂ) • fourier j

theorem hasSum_ringWindowCovarianceFourierPath (W L : ℕ) (left : Bool) (U : Set ℂ) :
    HasSum (fun j : ℤ ↦ (ringWindowExpectedSignedMassPower W L left U j:ℂ) • fourier j)
      (ringWindowCovarianceFourierPath W L left U) := by
  let F (j : ℤ) : C(UnitAddCircle, ℂ) := (ringWindowExpectedSignedMassPower W L left U j:ℂ) • fourier j
  have hZero (j : ℤ) (hj : j ∉ ringSignedFrequencies L) : F j = 0 := by
    simp only [F,ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_right hj,integral_zero,
      Complex.ofReal_zero]
    exact zero_smul ℂ (fourier j : C(UnitAddCircle, ℂ))
  have h : HasSum F (∑' j, F j) := (summable_of_ne_finset_zero hZero).hasSum
  rw [tsum_eq_sum hZero] at h
  exact h

theorem norm_sub_ringWindowCovarianceFourierPath_le (W L : ℕ) (left : Bool) (U : Set ℂ)
    {g : ℤ → ℝ} (hg : Summable g) {K : C(UnitAddCircle, ℂ)}
    (hK : HasSum (fun j : ℤ ↦ (g j:ℂ) • fourier j) K) :
    ‖ringWindowCovarianceFourierPath W L left U-K‖ ≤
      ∑' j : ℤ, |ringWindowExpectedSignedMassPower W L left U j-g j| := by
  let f := ringWindowExpectedSignedMassPower W L left U
  let D (j : ℤ) : C(UnitAddCircle, ℂ) := ((f j-g j:ℝ):ℂ) • fourier j
  have hD : HasSum D (ringWindowCovarianceFourierPath W L left U-K) := by
    have he (j : ℤ) : D j = (f j:ℂ) • fourier j-(g j:ℂ) • fourier j := by
      unfold D
      rw [Complex.ofReal_sub]
      exact sub_smul (f j:ℂ) (g j:ℂ) (fourier j)
    rw [show D = (fun j ↦ (f j:ℂ) • fourier j-(g j:ℂ) • fourier j) from funext he]
    exact (hasSum_ringWindowCovarianceFourierPath W L left U).sub hK
  have hB (j : ℤ) : ‖D j‖ ≤ |f j-g j| := by
    unfold D
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have h1 : ‖(fourier j : C(UnitAddCircle, ℂ))‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ le_of_eq (Circle.norm_coe _)
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hAbs : Summable (fun j ↦ |f j-g j|) := by
    simpa only [Real.norm_eq_abs] using
      ((summable_ringWindowExpectedSignedMassPower W L left U).sub hg).norm
  have hS : Summable (fun j ↦ ‖D j‖) := hAbs.of_norm_bounded (by simpa only [norm_norm] using hB)
  rw [← hD.tsum_eq]
  exact (norm_tsum_le_tsum_norm hS).trans (hS.tsum_le_tsum hB hAbs)

theorem tendsto_ringWindowCovarianceFourierPath_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hComp : ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
      (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real S)) :
    Tendsto (fun n ↦ ringWindowCovarianceFourierPath (m n+2) (k n+1) left (U n)) atTop
      (𝓝 (circleMassCovariancePath (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)))) := by
  have hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1 :=
    Eventually.of_forall fun n z hz ↦ (hSub n z hz).trans (hr' n)
  have hSum := (hasSum_expected_ringWindowMassFourier_of_weakLimit m k hk hK left U hU hBulk
    hCount hWeak ha hC hComp).1
  have hSeries := (hasSum_ringWindowMassCovarianceFourierSeries_of_weakLimit m k hk hK left U hU hBulk
    hCount hWeak ha hC hComp).1
  have h := tendsto_tsum_abs_sub_ringWindowExpectedSignedMassPower_of_weakLimit
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius left U hU hSub hCount hWeak ha hC hComp
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall fun n ↦ ?_) h
  rw [dist_eq_norm]
  exact norm_sub_ringWindowCovarianceFourierPath_le (m n+2) (k n+1) left (U n) hSum.summable hSeries

end NHBandPoisson
