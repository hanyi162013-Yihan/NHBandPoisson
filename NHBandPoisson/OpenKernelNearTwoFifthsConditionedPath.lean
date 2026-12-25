module

public import NHBandPoisson.OpenKernelNearTwoFifthsJointPath
public import NHBandPoisson.OpenPathBoundaryPairRectangles
public import NHBandPoisson.WeakProductConditioning

/-! Fixing a positive continuity event for the boundary increments
preserves the Brownian limit of the full log-mass path. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_openPinnedKernelPath_given_boundaryPair_of_joint_limit
    (m w : ℕ → ℕ) (z : ℕ → ℂ) {η : ℝ}
    (hJ : Tendsto (fun n ↦ (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)).map
        (openPathAndBoundaryPair (m n))) atTop
      (𝓝 ((poissonSwitchBrownianPathLaw.map
          (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f)).prod
        (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
          openPathTwoFifthsBoundaryPairCovariance))))
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E)
    (hNull : ProbabilityTheory.multivariateGaussian (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
      openPathTwoFifthsBoundaryPairCovariance (frontier E) = 0)
    (hPos : 0 < (ProbabilityTheory.multivariateGaussian (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
      openPathTwoFifthsBoundaryPairCovariance).real E) :
    Tendsto (fun n ↦ conditionedObservationLaw (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) :
          Measure (Fin (m n + 1) → ℝ))
        (measurable_fst.comp (continuous_openPathAndBoundaryPair (m n)).measurable)
        (openPathBoundaryPair ⁻¹' E)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) := by
  let P (n : ℕ) := scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n)
  let J (n : ℕ) := (P n).map (openPathAndBoundaryPair (m n))
  have h := tendsto_conditionedObservationLaw_fst_of_prod_limit J _ _ hJ hE hNull hPos
  refine h.congr fun n ↦ ?_
  have hMap : MeasurePreserving (openPathAndBoundaryPair (m n)) (P n : Measure _) (J n : Measure _) :=
    ⟨(continuous_openPathAndBoundaryPair (m n)).measurable, rfl⟩
  have hPre : openPathAndBoundaryPair (m n) ⁻¹' (univ ×ˢ E) = openPathBoundaryPair ⁻¹' E := by
    ext x
    simp [openPathAndBoundaryPair]
  simpa only [hPre] using (conditionedObservationLaw_comp_of_measurePreserving
    hMap measurable_fst (MeasurableSet.univ.prod hE)).symm

theorem tendsto_openPinnedKernelPath_given_boundaryPair_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η))
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E)
    (hNull : ProbabilityTheory.multivariateGaussian (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
      openPathTwoFifthsBoundaryPairCovariance (frontier E) = 0)
    (hPos : 0 < (ProbabilityTheory.multivariateGaussian (openPathTwoFifthsBoundaryPairMean ((5 / 12) * η))
      openPathTwoFifthsBoundaryPairCovariance).real E) :
    Tendsto (fun n ↦ conditionedObservationLaw (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) :
          Measure (Fin (m n + 1) → ℝ))
        (measurable_fst.comp (continuous_openPathAndBoundaryPair (m n)).measurable)
        (openPathBoundaryPair ⁻¹' E)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) :=
  tendsto_openPinnedKernelPath_given_boundaryPair_of_joint_limit m w z
    (tendsto_openPinnedKernelPathAndBoundaryPair_nearTwoFifths_of_threeFifthsWidth m w hm hw z hScale hRadius)
    hE hNull hPos

theorem tendsto_openPinnedKernelPath_given_boundaryRectangle_nearTwoFifths_of_threeFifthsWidth
    (m w : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop) (z : ℕ → ℂ)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / (((w n + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ)))
      atTop (𝓝 0))
    {η : ℝ} (hRadius : Tendsto (fun n ↦ Real.sqrt ((w n + 2 : ℕ) : ℝ) * (‖z n‖ ^ 2 - 2 / 5))
      atTop (𝓝 η))
    {l₀ r₀ l₁ r₁ : ℝ} (h₀ : l₀ < r₀) (h₁ : l₁ < r₁) :
    Tendsto (fun n ↦ conditionedObservationLaw (scaledOpenPinnedKernelIncrementLaw (w n) (m n) (z n) :
          Measure (Fin (m n + 1) → ℝ))
        (measurable_fst.comp (continuous_openPathAndBoundaryPair (m n)).measurable)
        (openPathBoundaryPair ⁻¹' openPathBoundaryPairRectangle l₀ r₀ l₁ r₁)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map
        (fun f ↦ Real.sqrt ((5 / 2 : ℝ) / poissonSwitchVarianceRate) • f))) :=
  tendsto_openPinnedKernelPath_given_boundaryPair_nearTwoFifths_of_threeFifthsWidth m w hm hw z hScale hRadius
    (measurableSet_openPathBoundaryPairRectangle l₀ r₀ l₁ r₁)
    (openPathTwoFifthsBoundaryPairLaw_rectangle_null_frontier ((5 / 12) * η) h₀ h₁)
    (openPathTwoFifthsBoundaryPairLaw_rectangle_pos ((5 / 12) * η) h₀ h₁)

end NHBandPoisson
