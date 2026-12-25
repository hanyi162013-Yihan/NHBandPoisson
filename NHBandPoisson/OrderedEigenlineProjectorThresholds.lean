module

public import NHBandPoisson.OrderedEigenlineProjectorMarginal

/-! Strict thresholds in finitely many real or imaginary projector
coordinates may be used to condition the full weak limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I R : Type*} {k : ℕ}

def eigenlineProjectorPartReadout (rs : Fin k → R × R) (i : Fin k → I) (imag : Fin k → Bool)
    (x : R × R → I → ℂ) : ℕ → Fin k → ℝ :=
  fun _ j ↦ complexPart (imag j) (x (rs j) (i j))

theorem continuous_eigenlineProjectorPartReadout
    (rs : Fin k → R × R) (i : Fin k → I) (imag : Fin k → Bool) :
    Continuous (eigenlineProjectorPartReadout rs i imag) :=
  continuous_pi fun _ ↦ continuous_pi fun j ↦ (continuous_complexPart (imag j)).comp
    ((continuous_apply (i j)).comp (continuous_apply (rs j)))

def eigenlineProjectorThresholdLabel {X K : Type*} (c : X → K)
    (rs : Fin k → R × R) (i : Fin k → I) (imag : Fin k → Bool) (b : Fin k → ℝ)
    (p : X × (R × R → I → ℂ)) : K × (Fin k → Bool) :=
  eigenlineRowThresholdLabel c (fun _ ↦ 0) id b (p.1, eigenlineProjectorPartReadout rs i imag p.2)

theorem measurable_eigenlineProjectorThresholdLabel {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]
    {c : X → K} (hc : Measurable c) (rs : Fin k → R × R) (i : Fin k → I)
    (imag : Fin k → Bool) (b : Fin k → ℝ) :
    Measurable (eigenlineProjectorThresholdLabel c rs i imag b) := by
  have hD : Measurable (eigenlineProjectorPartReadout rs i imag) := by
    apply measurable_pi_iff.mpr
    intro r
    apply measurable_pi_iff.mpr
    intro j
    exact (continuous_complexPart (imag j)).measurable.comp
      ((measurable_pi_apply (i j)).comp (measurable_pi_apply (rs j)))
  exact (measurable_eigenlineRowThresholdLabel hc (fun _ ↦ 0) id b).comp
    (measurable_fst.prodMk (hD.comp measurable_snd))

variable [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem ae_orderedGaussianProjectionProjectorGeometryLaw_part_ne
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ unitGramCovariances I)
    (rs : ℕ × ℕ) (j : I) (imag : Bool) (hPart : imag = false ∨ rs.1 ≠ rs.2) (t : ℝ) :
    ∀ᵐ p ∂(orderedGaussianProjectionProjectorGeometryLaw Q : Measure (X × (ℕ × ℕ → I → ℂ))),
      complexPart imag (p.2 rs j) ≠ t := by
  by_cases hOff : rs.1 ≠ rs.2
  · exact ae_orderedGaussianProjectionProjectorGeometryLaw_offDiagonalPart_ne Q hQ rs hOff j imag t
  have hRe := hPart.resolve_right hOff
  have hDiag : (rs.1, rs.1) = rs := Prod.ext rfl (not_ne_iff.mp hOff)
  let ν : Measure (X × (ℕ × ℕ → I → ℂ)) := orderedGaussianProjectionProjectorGeometryLaw Q
  let D : X × (ℕ × ℕ → I → ℂ) → X × (ℕ → I → ℝ) := projectorDiagonalReadout
  have hD : Measurable D := continuous_projectorDiagonalReadout.measurable
  have hMap : ν.map D = (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q : Measure (X × (ℕ → I → ℝ))) :=
    congrArg ProbabilityMeasure.toMeasure (map_orderedGaussianProjectionProjectorGeometryLaw_diagonal Q)
  have h : ∀ᵐ p ∂ν.map D, p.2 rs.1 j ≠ t := by
    rw [hMap]
    exact ae_orderedSquaredGaussianProjectionRowsWithGeometryLaw_coordinate_ne Q hQ rs.1 j t
  simpa only [D, projectorDiagonalReadout, projectorDiagonalReal, hDiag, hRe, complexPart, Bool.false_eq_true,
    ite_false] using ae_of_ae_map hD.aemeasurable h

set_option maxHeartbeats 8000000 in
theorem tendsto_eigenlineProjectorThresholdLabel_of_weak [PseudoMetrizableSpace X]
    {K : Type*} [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K]
    [DiscreteMeasurableSpace K]
    (P : ℕ → ProbabilityMeasure (X × (ℕ × ℕ → I → ℂ)))
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ a ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), a.2 ∈ unitGramCovariances I)
    (hWeak : Tendsto P atTop (𝓝 (orderedGaussianProjectionProjectorGeometryLaw Q)))
    {c : X → K} (hc : Continuous c) (rs : Fin k → ℕ × ℕ) (i : Fin k → I) (imag : Fin k → Bool)
    (hPart : ∀ j, imag j = false ∨ (rs j).1 ≠ (rs j).2) (b : Fin k → ℝ) :
    let Y := X × (ℕ × ℕ → I → ℂ)
    let U := eigenlineProjectorThresholdLabel c rs i imag b
    let hU := measurable_eigenlineProjectorThresholdLabel hc.measurable rs i imag b
    let ν : Measure Y := orderedGaussianProjectionProjectorGeometryLaw Q
    TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E) (fun E ↦ (ν.map U).real E) atTop ∧
    ∀ E : Set (K × (Fin k → Bool)), 0 < ν.real (U ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (U ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
        (measurable_id.prodMk hU) (U ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E))) := by
  intro Y U hU ν
  let D (p : Y) := (p.1, eigenlineProjectorPartReadout rs i imag p.2)
  have hD : Continuous D := continuous_fst.prodMk
    ((continuous_eigenlineProjectorPartReadout rs i imag).comp continuous_snd)
  have hAtom : ∀ᵐ p ∂ν, ∀ j, (D p).2 0 j ≠ b j :=
    ae_all_iff.mpr fun j ↦ ae_orderedGaussianProjectionProjectorGeometryLaw_part_ne
      Q hQ (rs j) (i j) (imag j) (hPart j) (b j)
  have hC : ∀ᵐ p ∂ν, ContinuousAt U p := by
    filter_upwards [hAtom] with p hp
    have h := (hc.comp continuous_fst).continuousAt.prodMk
      ((continuousAt_orderedEigenlineRowThresholds (fun _ ↦ 0) id b hp).comp continuous_snd.continuousAt)
    exact h.comp hD.continuousAt
  exact tendsto_discreteLabelLaw_of_ae_continuous P _ hWeak hU hC

end NHBandPoisson
