module

public import NHBandPoisson.GaussianCoordinateBox
public import NHBandPoisson.OpenKernelNearTwoFifthsSublinearWidthReadout
public import NHBandPoisson.OpenPathTwoFifthsBoundaryWindowPositive
public import NHBandPoisson.OpenPathTwoFifthsBoundaryWindowIndependence

/-! Any fixed number of increments from each end of the actual kernel
converges jointly with its Brownian path throughout the sublinear range. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

open PlanarPoissonSample

def openPathAndBoundaryWindow (m d : ℕ) (x : Fin (m + 1) → ℝ) :
    C(unitInterval, ℝ) × EuclideanSpace ℝ (Fin 2 × Fin d) :=
  openPathAndCoordinates m (openPathBoundaryWindowIndex (d := d) m) x

theorem continuous_openPathAndBoundaryWindow (m d : ℕ) : Continuous (openPathAndBoundaryWindow m d) :=
  continuous_openPathAndCoordinates m (openPathBoundaryWindowIndex (d := d) m)

theorem tendsto_openPinnedKernelPathAndBoundaryWindow_nearTwoFifths_of_sublinearWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ) (d : ℕ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η)) :
    Tendsto (fun n ↦ (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)).map
      (openPathAndBoundaryWindow (m n) d)) atTop
      (𝓝 ((poissonSwitchBrownianPathLaw.map
          (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f)).prod
        (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryWindowMean d ((5 / 12) * η))
          (openPathTwoFifthsBoundaryWindowCovariance d)))) := by
  let W (n : ℕ) : ℝ := (w n + 2 : ℕ)
  let a (n : ℕ) := ((5 * ‖z n‖ ^ 2 - 2) / 12) * Real.sqrt (W n)
  let v (n : ℕ) := openKernelBoundaryTiltVector (m n) (W n) (‖z n‖ ^ 2)
  let e (n : ℕ) := openPathBoundaryWindowIndex (d := d) (m n)
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  let Q (n : ℕ) := openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num) (v n)
  let G := multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryWindowMean d ((5 / 12) * η))
    (openPathTwoFifthsBoundaryWindowCovariance d)
  let B := |η| + 1
  have hB : 0 ≤ B := by unfold B; positivity
  have ha : Tendsto a atTop (𝓝 ((5 / 12) * η)) :=
    (hRadius.const_mul (5 / 12 : ℝ)).congr fun n ↦ by unfold a W; ring
  have hRadius' : ∀ᶠ n in atTop, Real.sqrt (W n) * |‖z n‖ ^ 2 - 2 / 5| ≤ B := by
    have h := (continuous_abs.tendsto η).comp hRadius
    filter_upwards [h.eventually (Iio_mem_nhds (lt_add_one |η|))] with n hn
    change |Real.sqrt (W n) * (‖z n‖ ^ 2 - 2 / 5)| < B at hn
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    exact hn.le
  have hv : ∀ᶠ n in atTop, (∑ i, |v n i|) ≤ (5 / 6) * B := by
    filter_upwards [hRadius'] with n hn
    exact (sum_abs_openKernelBoundaryTiltVector_le _ _ _).trans
      (mul_le_mul_of_nonneg_left hn (by norm_num))
  have hQ : Tendsto (fun n ↦ (Q n).map (fun x ↦ gaussianCoordinateMap (e n) (WithLp.toLp 2 x))) atTop (𝓝 G) :=
    tendsto_openPathFlatLinearTiltedIncrementLaw_boundaryWindow m hm d ha
  have hReg := exists_openPathTwoFifths_coordinateRegression_sum_abs_le m e
    (openPathTwoFifthsBoundaryWindowCovariance d) (posDef_openPathTwoFifthsBoundaryWindowCovariance d)
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
        tendsto_openPathTwoFifthsBoundaryWindowCovariance_of_length m hm i j)
  have hJ := tendsto_openPathFlatLinearTiltedIncrementLaw_pathAndCoordinates m hm v hv e G hQ hReg
  have hScale' : quadraticRingBridgeScale (2 / 5) = Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) := by
    unfold quadraticRingBridgeScale
    congr 1
    field_simp [poissonSwitchVarianceRate_pos.ne']
    norm_num
  rw [hScale'] at hJ
  exact tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P Q (fun n ↦ openPathAndBoundaryWindow (m n) d)
    (fun n ↦ (continuous_openPathAndBoundaryWindow (m n) d).measurable)
    (tendsto_tvDist_openPinnedKernelIncrementLaw_nearTwoFifths_of_sublinearWidth m w hm hw z
      hScale hB hRadius') hJ

theorem tendsto_openPinnedKernelBoundaryWindow_nearTwoFifths_of_sublinearWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ) (d : ℕ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η)) :
    Tendsto (fun n ↦ (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)).map
      (openPathBoundaryWindow (d := d))) atTop
      (𝓝 (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryWindowMean d ((5 / 12) * η))
        (openPathTwoFifthsBoundaryWindowCovariance d))) := by
  have hJ := tendsto_openPinnedKernelPathAndBoundaryWindow_nearTwoFifths_of_sublinearWidth
    m w hm hw z d hScale hRadius
  have h := (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hJ
  rw [ProbabilityMeasure.map_snd_prod] at h
  refine h.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map Prod.snd (Measure.map (openPathAndBoundaryWindow (m n) d)
      (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) : Measure _)) =
    Measure.map (openPathBoundaryWindow (d := d)) _
  rw [Measure.map_map measurable_snd (continuous_openPathAndBoundaryWindow (m n) d).measurable]
  rfl

theorem tendsto_openPinnedKernelPath_given_boundaryWindow_nearTwoFifths_of_sublinearWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ) (d : ℕ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η))
    {E : Set (EuclideanSpace ℝ (Fin 2 × Fin d))} (hE : MeasurableSet E)
    (hNull : multivariateGaussian (openPathTwoFifthsBoundaryWindowMean d ((5 / 12) * η))
      (openPathTwoFifthsBoundaryWindowCovariance d) (frontier E) = 0)
    (hPos : 0 < (multivariateGaussian (openPathTwoFifthsBoundaryWindowMean d ((5 / 12) * η))
      (openPathTwoFifthsBoundaryWindowCovariance d)).real E) :
    Tendsto (fun n ↦ conditionedObservationLaw (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) :
          Measure (Fin (m n + 1) → ℝ))
        (measurable_fst.comp (continuous_openPathAndBoundaryWindow (m n) d).measurable)
        ((openPathBoundaryWindow (d := d)) ⁻¹' E)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) := by
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  let J (n : ℕ) := (P n).map (openPathAndBoundaryWindow (m n) d)
  have hJ := tendsto_openPinnedKernelPathAndBoundaryWindow_nearTwoFifths_of_sublinearWidth
    m w hm hw z d hScale hRadius
  have h := tendsto_conditionedObservationLaw_fst_of_prod_limit J _ _ hJ hE hNull hPos
  refine h.congr fun n ↦ ?_
  have hMap : MeasurePreserving (openPathAndBoundaryWindow (m n) d) (P n : Measure _) (J n : Measure _) :=
    ⟨(continuous_openPathAndBoundaryWindow (m n) d).measurable, rfl⟩
  have hPre : openPathAndBoundaryWindow (m n) d ⁻¹' (univ ×ˢ E) = openPathBoundaryWindow ⁻¹' E := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, true_and]
    rfl
  simpa only [hPre] using (conditionedObservationLaw_comp_of_measurePreserving
    hMap measurable_fst (MeasurableSet.univ.prod hE)).symm


theorem tendsto_openPinnedKernelPath_given_boundaryWindowBox_nearTwoFifths_of_sublinearWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ) (d : ℕ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / ((w n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η))
    {l u : Fin 2 × Fin d → ℝ} (h : ∀ i, l i < u i) :
    Tendsto (fun n ↦ conditionedObservationLaw (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) :
          Measure (Fin (m n + 1) → ℝ))
        (measurable_fst.comp (continuous_openPathAndBoundaryWindow (m n) d).measurable)
        ((openPathBoundaryWindow (d := d)) ⁻¹' gaussianCoordinateBox l u)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) := by
  let a := openPathTwoFifthsBoundaryWindowMean d ((5 / 12) * η)
  have hA := posDef_openPathTwoFifthsBoundaryWindowCovariance d
  exact tendsto_openPinnedKernelPath_given_boundaryWindow_nearTwoFifths_of_sublinearWidth
    m w hm hw z d hScale hRadius (isOpen_gaussianCoordinateBox l u).measurableSet
    (multivariateGaussian_coordinateBox_null_frontier a hA l u)
    (multivariateGaussian_coordinateBox_pos a hA h)

end NHBandPoisson
