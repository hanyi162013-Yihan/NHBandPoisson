module

public import NHBandPoisson.OpenPathTwoFifthsBoundaryPairLimit
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Rectangles with nonempty intervals are positive continuity events for
the limiting Gaussian boundary pair. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix NNReal

namespace NHBandPoisson

def openPathBoundaryPairCoordinates (y : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (y 0, y 1)

theorem continuous_openPathBoundaryPairCoordinates : Continuous openPathBoundaryPairCoordinates :=
  (EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous

theorem map_openPathTwoFifthsBoundaryPairLaw_coordinates (a : ℝ) :
    (multivariateGaussian (openPathTwoFifthsBoundaryPairMean a)
      openPathTwoFifthsBoundaryPairCovariance).map openPathBoundaryPairCoordinates =
      (gaussianReal (a * openPathTwoFifthsBoundaryVariance) openPathTwoFifthsBoundaryVariance.toNNReal).prod
        (gaussianReal (-a * openPathTwoFifthsBoundaryVariance) openPathTwoFifthsBoundaryVariance.toNNReal) := by
  let A := openPathTwoFifthsBoundaryPairCovariance
  let u := openPathTwoFifthsBoundaryPairMean a
  let μ := multivariateGaussian u A
  have hA : A.PosSemidef := Matrix.PosSemidef.one.smul openPathTwoFifthsBoundaryVariance_pos.le
  let L := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (EuclideanSpace.proj 1)
  have hLaw : HasGaussianLaw openPathBoundaryPairCoordinates μ :=
    IsGaussian.hasGaussianLaw_id.map_fun L
  have hI : IndepFun (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (fun y ↦ y 1) μ :=
    HasGaussianLaw.indepFun_of_covariance_eq_zero hLaw (by
      rw [covariance_eval_multivariateGaussian hA]
      simp [A, openPathTwoFifthsBoundaryPairCovariance])
  have h0 := measurePreserving_eval_multivariateGaussian (μ := u) hA (i := 0)
  have h1 := measurePreserving_eval_multivariateGaussian (μ := u) hA (i := 1)
  change μ.map (fun y ↦ (y 0, y 1)) = _
  rw [hI.map_prod_eq_prod_map_map h0.measurable.aemeasurable h1.measurable.aemeasurable, h0.map_eq, h1.map_eq]
  simp [u, A, openPathTwoFifthsBoundaryPairMean, openPathTwoFifthsBoundaryPairCovariance]

def openPathBoundaryPairRectangle (l₀ r₀ l₁ r₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  openPathBoundaryPairCoordinates ⁻¹' (Ioo l₀ r₀ ×ˢ Ioo l₁ r₁)

theorem measurableSet_openPathBoundaryPairRectangle (l₀ r₀ l₁ r₁ : ℝ) :
    MeasurableSet (openPathBoundaryPairRectangle l₀ r₀ l₁ r₁) :=
  continuous_openPathBoundaryPairCoordinates.measurable (measurableSet_Ioo.prod measurableSet_Ioo)

private theorem gaussianReal_Ioo_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {l r : ℝ} (h : l < r) :
    0 < gaussianReal m v (Ioo l r) := by
  rw [gaussianReal_apply m hv, setLIntegral_pos_iff (measurable_gaussianPDF m v)]
  have hSupport : Function.support (gaussianPDF m v) = univ := by
    ext x
    simp [(gaussianPDF_pos m hv x).ne']
  rw [hSupport, univ_inter, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)

theorem openPathTwoFifthsBoundaryPairLaw_rectangle_pos (a : ℝ) {l₀ r₀ l₁ r₁ : ℝ}
    (h₀ : l₀ < r₀) (h₁ : l₁ < r₁) :
    0 < (multivariateGaussian (openPathTwoFifthsBoundaryPairMean a)
      openPathTwoFifthsBoundaryPairCovariance).real (openPathBoundaryPairRectangle l₀ r₀ l₁ r₁) := by
  let v := openPathTwoFifthsBoundaryVariance.toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr openPathTwoFifthsBoundaryVariance_pos).ne'
  change 0 < (multivariateGaussian _ _ (openPathBoundaryPairCoordinates ⁻¹' (Ioo l₀ r₀ ×ˢ Ioo l₁ r₁))).toReal
  apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [← Measure.map_apply continuous_openPathBoundaryPairCoordinates.measurable
    (measurableSet_Ioo.prod measurableSet_Ioo), map_openPathTwoFifthsBoundaryPairLaw_coordinates, Measure.prod_prod]
  exact mul_ne_zero (gaussianReal_Ioo_pos _ hv h₀).ne' (gaussianReal_Ioo_pos _ hv h₁).ne'

theorem openPathTwoFifthsBoundaryPairLaw_rectangle_null_frontier (a : ℝ) {l₀ r₀ l₁ r₁ : ℝ}
    (h₀ : l₀ < r₀) (h₁ : l₁ < r₁) :
    multivariateGaussian (openPathTwoFifthsBoundaryPairMean a) openPathTwoFifthsBoundaryPairCovariance
      (frontier (openPathBoundaryPairRectangle l₀ r₀ l₁ r₁)) = 0 := by
  let v := openPathTwoFifthsBoundaryVariance.toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr openPathTwoFifthsBoundaryVariance_pos).ne'
  refine measure_mono_null (continuous_openPathBoundaryPairCoordinates.frontier_preimage_subset _) ?_
  rw [← Measure.map_apply continuous_openPathBoundaryPairCoordinates.measurable isClosed_frontier.measurableSet,
    map_openPathTwoFifthsBoundaryPairLaw_coordinates, frontier_prod_eq, frontier_Ioo h₀, frontier_Ioo h₁]
  have hPair (m l r : ℝ) : gaussianReal m v {l, r} = 0 := by
    apply gaussianReal_absolutelyContinuous m hv
    rw [show ({l, r} : Set ℝ) = {l} ∪ {r} by ext x; simp [or_comm]]
    exact measure_union_null (measure_singleton l) (measure_singleton r)
  apply measure_union_null
  · rw [Measure.prod_prod, hPair, mul_zero]
  · rw [Measure.prod_prod, hPair, zero_mul]

end NHBandPoisson
