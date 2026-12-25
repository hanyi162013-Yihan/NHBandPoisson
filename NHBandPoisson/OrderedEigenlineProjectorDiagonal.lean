module

public import NHBandPoisson.OrderedRingOpenEigenlineProjectorRowsLimit
public import NHBandPoisson.OrderedEigenlineRowThresholds

/-! The real diagonal of the normalized projector gives the scaled
coordinate shares and retains the same finite threshold laws. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Matrix Matrix.Norms.L2Operator ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def projectorDiagonalReal {I : Type*} (x : ℕ × ℕ → I → ℂ) (r : ℕ) (j : I) : ℝ :=
  (x (r, r) j).re

theorem continuous_projectorDiagonalReal {I : Type*} : Continuous (projectorDiagonalReal (I := I)) :=
  continuous_pi fun r ↦ continuous_pi fun j ↦
    Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply (r, r)))

def projectorDiagonalReadout {X I : Type*} (p : X × (ℕ × ℕ → I → ℂ)) : X × (ℕ → I → ℝ) :=
  (p.1, projectorDiagonalReal p.2)

theorem continuous_projectorDiagonalReadout {X I : Type*} [TopologicalSpace X] :
    Continuous (projectorDiagonalReadout (X := X) (I := I)) :=
  continuous_fst.prodMk (continuous_projectorDiagonalReal.comp continuous_snd)

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem projectorDiagonalReal_orderedRingOpenSelectedEigenlineProjectorRows {n L : ℕ}
    (ordinaryOpen left : I → Bool)
    (s : I → BandMatrix (n + 2) L → Fin (Fintype.card (Site (n + 2) L)))
    (b : I → BandMatrix (n + 2) L → Fin L) (x : BandMatrix (n + 2) L) :
    projectorDiagonalReal (orderedRingOpenSelectedEigenlineProjectorRows ordinaryOpen left s b x) =
      orderedRingOpenSelectedEigenlineRows ordinaryOpen left s b x := by
  funext r j
  by_cases hr : r < n + 2
  · simp only [projectorDiagonalReal, orderedRingOpenSelectedEigenlineProjectorRows, padFiniteProjectorRows,
      dite_eq_left hr, selectedRingOpenEigenlineProjectorRows, selectedOrientedEigenlineProjectorEntry,
      orderedRingOpenSelectedEigenlineRows, selectedOrientedEigenlineCoordinateShare,
      blockNormalizedEigenlineProjector, eigenlineCoordinateShares, Embedding.refl_apply]
    simp [Complex.mul_re, Complex.div_ofReal_re]
  · simp [projectorDiagonalReal, orderedRingOpenSelectedEigenlineProjectorRows, orderedRingOpenSelectedEigenlineRows,
      padFiniteProjectorRows, hr]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

set_option maxHeartbeats 7000000 in
theorem map_orderedGaussianProjectionProjectorGeometryLaw_diagonal
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2))) :
    (orderedGaussianProjectionProjectorGeometryLaw Q).map projectorDiagonalReadout =
      orderedSquaredGaussianProjectionRowsWithGeometryLaw Q := by
  let A := X × GaussianCovarianceCone (I × Fin 2)
  let V := EuclideanSpace ℝ (I × Fin 2)
  let μ := (Q : Measure A).prod (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V))
  let F := orderedComplexGaussianProjectionRowsReadout (X := X) (I := I)
  let G := orderedSquaredGaussianProjectionRowsReadout (X := X) (I := I)
  let T (p : X × (ℕ → I → ℂ)) := (p.1, complexProjectionRowProjectors p.2)
  let D := projectorDiagonalReadout (X := X) (I := I)
  have hF : Measurable F := continuous_orderedComplexGaussianProjectionRowsReadout.measurable
  have hTC : Continuous T := continuous_fst.prodMk (continuous_complexProjectionRowProjectors.comp continuous_snd)
  have hT : Measurable T := hTC.measurable
  have hD : Measurable D := continuous_projectorDiagonalReadout.measurable
  have hEq : D ∘ (T ∘ F) = G := by
    funext p
    refine Prod.ext rfl ?_
    funext r j
    let w := sampleGaussianAtCovariance (p.1.2, p.2 r)
    let z := complexValuesOfEuclidean w j
    change (z * conj z).re = squaredComplexEuclideanCoordinates w j
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.sq_norm]
    simp only [Complex.normSq_apply, complexValuesOfEuclidean, squaredComplexEuclideanCoordinates, z,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    ring
  apply ProbabilityMeasure.toMeasure_injective
  change (((μ.map F).map T).map D) = μ.map G
  rw [Measure.map_map hT hF, Measure.map_map hD (hT.comp hF), hEq]

set_option maxHeartbeats 8700000 in
theorem tendsto_eigenlineProjectorDiagonalThresholdLabel_of_weak [PseudoMetrizableSpace X]
    {K : Type*} [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K]
    [DiscreteMeasurableSpace K]
    (P : ℕ → ProbabilityMeasure (X × (ℕ × ℕ → I → ℂ)))
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ a ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), a.2 ∈ unitGramCovariances I)
    (hWeak : Tendsto P atTop (𝓝 (orderedGaussianProjectionProjectorGeometryLaw Q)))
    {c : X → K} (hc : Continuous c) {k : ℕ} (r : Fin k → ℕ) (i : Fin k → I) (b : Fin k → ℝ) :
    let Y := X × (ℕ × ℕ → I → ℂ)
    let U := eigenlineRowThresholdLabel c r i b ∘ projectorDiagonalReadout
    let hU := (measurable_eigenlineRowThresholdLabel hc.measurable r i b).comp continuous_projectorDiagonalReadout.measurable
    let ν : Measure Y := orderedGaussianProjectionProjectorGeometryLaw Q
    TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E) (fun E ↦ (ν.map U).real E) atTop ∧
    ∀ E : Set (K × (Fin k → Bool)), 0 < ν.real (U ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (U ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y)
        (measurable_id.prodMk hU) (U ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E))) := by
  intro Y U hU ν
  let D : Y → X × (ℕ → I → ℝ) := projectorDiagonalReadout
  have hD : Continuous D := continuous_projectorDiagonalReadout
  have hMap : ν.map D = (orderedSquaredGaussianProjectionRowsWithGeometryLaw Q : Measure (X × (ℕ → I → ℝ))) :=
    congrArg ProbabilityMeasure.toMeasure (map_orderedGaussianProjectionProjectorGeometryLaw_diagonal Q)
  have hAtom : ∀ᵐ p ∂ν, ∀ j, (D p).2 (r j) (i j) ≠ b j := by
    have h : ∀ᵐ p ∂ν.map D, ∀ j, p.2 (r j) (i j) ≠ b j := by
      rw [hMap]
      exact ae_all_iff.mpr fun j ↦ ae_orderedSquaredGaussianProjectionRowsWithGeometryLaw_coordinate_ne
        Q hQ (r j) (i j) (b j)
    exact ae_of_ae_map hD.measurable.aemeasurable h
  have hC : ∀ᵐ p ∂ν, ContinuousAt U p := by
    filter_upwards [hAtom] with p hp
    have h := (hc.comp continuous_fst).continuousAt.prodMk
      ((continuousAt_orderedEigenlineRowThresholds r i b hp).comp continuous_snd.continuousAt)
    exact h.comp hD.continuousAt
  exact tendsto_discreteLabelLaw_of_ae_continuous P _ hWeak hU hC

end NHBandPoisson
