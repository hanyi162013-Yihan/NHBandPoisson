module

public import NHBandPoisson.FlatEigenlinePowerMomentLimit
public import NHBandPoisson.GroupedPowerMomentWeights

/-! Disjoint sets of spherical blocks give diagonal limiting covariance,
even when the unit weights in each set depend on the observed geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I]

def disjointPowerWeights (w : I → J → ℝ) (i : I) (j : I × J) : ℝ :=
  groupedPowerWeights id w i j

omit [Fintype I] in
theorem measurable_disjointPowerWeights {A : Type*} [MeasurableSpace A]
    {w : A → I → J → ℝ} (hw : Measurable w) :
    Measurable (fun a ↦ disjointPowerWeights (w a)) :=
  measurable_groupedPowerWeights id hw

theorem sum_disjointPowerWeights_mul [Fintype J] (w : I → J → ℝ)
    (i k : I) :
    (∑ j, disjointPowerWeights w i j * disjointPowerWeights w k j) =
      if i = k then ∑ j, (w i j) ^ 2 else 0 := by
  have h := sum_groupedPowerWeights_mul id w i k
  by_cases hik : i = k
  · subst k
    simpa only [disjointPowerWeights, id_eq, ite_true, pow_two] using h
  · simpa only [disjointPowerWeights, id_eq, ite_eq_right hik] using h

def disjointPowerMomentCovariance (p : I → ℕ) : GaussianCovarianceCone I :=
  ⟨sphericalPowerMomentCovariance p ⊙ 1,
    (posSemidef_sphericalPowerMomentCovariance p).hadamard Matrix.PosSemidef.one⟩

theorem profilePowerMomentCovariance_disjoint [Fintype J] (p : I → ℕ) (w : I → J → ℝ)
    (hw : ∀ i, (∑ j, (w i j) ^ 2) = 1) :
    profilePowerMomentCovariance p (disjointPowerWeights w) = disjointPowerMomentCovariance p := by
  apply Subtype.ext
  ext i k
  simp only [profilePowerMomentCovariance, weightedPowerMomentCovariance, disjointPowerMomentCovariance,
    Matrix.hadamard_apply, powerWeightGram, sum_disjointPowerWeights_mul, hw]
  rw [Matrix.one_apply]

theorem disjointPowerMomentCovariance_apply (p : I → ℕ) (i k : I) :
    (disjointPowerMomentCovariance p).val i k = if i = k then sphericalPowerMomentCovariance p i i else 0 := by
  change sphericalPowerMomentCovariance p i k * (1 : Matrix I I ℝ) i k = _
  by_cases h : i = k <;> simp [Matrix.one_apply, h]

theorem coordinateWeightedProductSum_disjoint_apply [Fintype J] {B : Type*} [MeasurableSpace B]
    (w : I → J → ℝ) (F : B → EuclideanSpace ℝ I) (u : I × J → B) (i : I) :
    coordinateWeightedProductSum (disjointPowerWeights w) F u i =
      ∑ j, w i j * F (u (i, j)) i :=
  coordinateWeightedProductSum_grouped_apply id w F u i

set_option maxHeartbeats 1700000 in
theorem tendsto_disjointSphericalPowerMomentJointLaw {A J : ℕ → Type*} {X : Type*}
    [∀ n, MeasurableSpace (A n)] [∀ n, Fintype (J n)] [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (P : ∀ n, ProbabilityMeasure (A n)) {R : ∀ n, A n → X} (hR : ∀ n, Measurable (R n))
    {w : ∀ n, A n → I → J n → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1)
    {Q : ProbabilityMeasure X} (hWeak : Tendsto (fun n ↦ (P n).map (R n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw ((P n : Measure (A n)).prod
        (Measure.pi fun _ : I × J n ↦ sphericalCoordinateShareLaw (N n + 1)))
        (measurable_coordinateWeightedProfileReadout (hR n) (measurable_disjointPowerWeights (hw n))
          (continuous_centeredSphericalPowerMomentFluctuation p (N n)).measurable))
      atTop (𝓝 (Q.prod (zeroMeanMultivariateGaussianLaw (disjointPowerMomentCovariance p).val))) := by
  let C := disjointPowerMomentCovariance p
  have hUnit n : ∀ᵐ a ∂(P n : Measure (A n)),
      ∀ i, (∑ j, (disjointPowerWeights (w n a) i j) ^ 2) = 1 := by
    filter_upwards [hNorm n] with a ha
    intro i
    have h := sum_disjointPowerWeights_mul (w n a) i i
    rw [ite_eq_left (rfl : i = i), ha i] at h
    simpa only [pow_two] using h
  let f (x : X) := (x, C)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hMap n :
      (P n).map (fun a ↦ (R n a, profilePowerMomentCovariance p (disjointPowerWeights (w n a)))) =
        ((P n).map (R n)).map f := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hf.measurable (hR n)]
    apply Measure.map_congr
    filter_upwards [hNorm n] with a ha
    exact congrArg (Prod.mk (R n a)) (profilePowerMomentCovariance_disjoint p (w n a) ha)
  have hWeak' := ((ProbabilityMeasure.continuous_map hf).tendsto Q).comp hWeak
  have hQ : Tendsto (fun n ↦ (P n).map (fun a ↦
      (R n a, profilePowerMomentCovariance p (disjointPowerWeights (w n a))))) atTop (𝓝 (Q.map f)) :=
    hWeak'.congr fun n ↦ (hMap n).symm
  have h := tendsto_weightedSphericalPowerMomentJointLaw_of_covariance_family p N hN P hR
    (fun n ↦ measurable_disjointPowerWeights (hw n)) hUnit hQ
  rw [gaussianCovarianceMarkedLaw_map_constant] at h
  exact h

end NHBandPoisson
