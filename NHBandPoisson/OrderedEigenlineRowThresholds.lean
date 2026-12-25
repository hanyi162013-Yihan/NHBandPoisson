module

public import NHBandPoisson.AlmostContinuousDiscreteLabels
public import NHBandPoisson.UnitGramOrderedMarginalLaw

/-! Any finite family of thresholds on an ordered row sequence gives a
discrete label continuous almost surely under the unit-Gram limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Matrix.Norms.L2Operator Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

def orderedEigenlineRowThresholds (r : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ)
    (x : ℕ → I → ℝ) : Fin k → Bool :=
  fun j ↦ decide (b j < x (r j) (i j))

theorem measurable_orderedEigenlineRowThresholds (r : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ) :
    Measurable (orderedEigenlineRowThresholds r i b) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_to_bool
  have hX : Measurable (fun x : ℕ → I → ℝ ↦ x (r j) (i j)) :=
    (measurable_pi_apply (i j)).comp (measurable_pi_apply (r j))
  have h : MeasurableSet {x : ℕ → I → ℝ | b j < x (r j) (i j)} :=
    measurableSet_lt measurable_const hX
  convert h using 1
  ext x
  simp [orderedEigenlineRowThresholds]

theorem continuousAt_orderedEigenlineRowThresholds (r : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ)
    {x : ℕ → I → ℝ} (hx : ∀ j, x (r j) (i j) ≠ b j) :
    ContinuousAt (orderedEigenlineRowThresholds r i b) x := by
  refine (continuousAt_const (y := orderedEigenlineRowThresholds r i b x)).congr_of_eventuallyEq ?_
  have h (j : Fin k) : ∀ᶠ y in 𝓝 x,
      orderedEigenlineRowThresholds r i b y j = orderedEigenlineRowThresholds r i b x j := by
    have hC : Continuous (fun a : ℕ → I → ℝ ↦ a (r j) (i j)) :=
      (continuous_apply (i j)).comp (continuous_apply (r j))
    rcases lt_or_gt_of_ne (hx j) with hLt | hGt
    · filter_upwards [hC.continuousAt.eventually (Iio_mem_nhds hLt)] with y hy
      simp [orderedEigenlineRowThresholds, not_lt.mpr hLt.le, not_lt.mpr (mem_Iio.mp hy).le]
    · filter_upwards [hC.continuousAt.eventually (Ioi_mem_nhds hGt)] with y hy
      simp [orderedEigenlineRowThresholds, hGt, mem_Ioi.mp hy]
  exact (eventually_all.mpr h).mono fun y hy ↦ funext hy

def eigenlineRowThresholdLabel {X K : Type*} (c : X → K)
    (r : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ) (p : X × (ℕ → I → ℝ)) : K × (Fin k → Bool) :=
  (c p.1, orderedEigenlineRowThresholds r i b p.2)

theorem measurable_eigenlineRowThresholdLabel
    {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]
    {c : X → K} (hc : Measurable c) (r : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ) :
    Measurable (eigenlineRowThresholdLabel c r i b) :=
  (hc.comp measurable_fst).prodMk ((measurable_orderedEigenlineRowThresholds r i b).comp measurable_snd)

set_option maxHeartbeats 4500000 in
theorem tendsto_eigenlineRowThresholdLabel_of_weak
    {X K : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K] [DiscreteMeasurableSpace K]
    (P : ℕ → ProbabilityMeasure (X × (ℕ → I → ℝ)))
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ a ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), a.2 ∈ unitGramCovariances I)
    (hWeak : Tendsto P atTop (𝓝 (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q)))
    {c : X → K} (hc : Continuous c) (r : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ) :
    let U := eigenlineRowThresholdLabel c r i b
    let hU := measurable_eigenlineRowThresholdLabel hc.measurable r i b
    let ν : Measure (X × (ℕ → I → ℝ)) := orderedSquaredGaussianProjectionRowsWithGeometryLaw Q
    TendstoUniformly (fun n E ↦ ((P n : Measure (X × (ℕ → I → ℝ))).map U).real E)
      (fun E ↦ (ν.map U).real E) atTop ∧
    ∀ E : Set (K × (Fin k → Bool)), 0 < ν.real (U ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (P n : Measure (X × (ℕ → I → ℝ))).real (U ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure (X × (ℕ → I → ℝ)))
        (measurable_id.prodMk hU) (U ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E))) := by
  intro U hU ν
  have hNoAtom : ∀ᵐ a ∂ν, ∀ j, a.2 (r j) (i j) ≠ b j :=
    ae_all_iff.mpr fun j ↦ ae_orderedSquaredGaussianProjectionRowsWithGeometryLaw_coordinate_ne
      Q hQ (r j) (i j) (b j)
  have hC : ∀ᵐ a ∂ν, ContinuousAt U a := by
    filter_upwards [hNoAtom] with a ha
    exact (hc.comp continuous_fst).continuousAt.prodMk
      ((continuousAt_orderedEigenlineRowThresholds r i b ha).comp continuous_snd.continuousAt)
  exact tendsto_discreteLabelLaw_of_ae_continuous P _ hWeak hU hC

end NHBandPoisson
