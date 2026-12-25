module

public import NHBandPoisson.OrderedEigenlineProjectorThresholds
public import NHBandPoisson.CircularGaussianProductComponentLaw

/-! Exact geometry-independent probabilities for strict one-entry events
on off-diagonal entries of the normalized projector limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

set_option maxHeartbeats 7200000 in
theorem real_orderedGaussianProjectionProjectorGeometryLaw_offDiagonalPart_tail
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ unitGramCovariances I)
    (rs : ℕ × ℕ) (hrs : rs.1 ≠ rs.2) (j : I) (imag : Bool) (t : ℝ) {E : Set X} (hE : MeasurableSet E) :
    (orderedGaussianProjectionProjectorGeometryLaw Q : Measure (X × (ℕ × ℕ → I → ℂ))).real
        {p | p.1 ∈ E ∧ t < complexPart imag (p.2 rs j)} =
      ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst).real E *
        (if 0 ≤ t then Real.exp (-(2 * t)) / 2 else 1 - Real.exp (2 * t) / 2) := by
  let A := X × (ℕ × ℕ → I → ℂ)
  let ν : Measure A := orderedGaussianProjectionProjectorGeometryLaw Q
  let η := circularGaussian (1 / 2)
  let μ := (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst
  let F (p : ℂ × ℂ) := p.2 * conj p.1
  let R (p : A) := (p.1, p.2 rs j)
  let B := {z : ℂ | t < complexPart imag z}
  have hR : Measurable R := measurable_fst.prodMk
    ((measurable_pi_apply j).comp ((measurable_pi_apply rs).comp measurable_snd))
  have hF : Measurable F := (continuous_snd.mul (Complex.continuous_conj.comp continuous_fst)).measurable
  have hB : MeasurableSet B := measurableSet_lt measurable_const (continuous_complexPart imag).measurable
  have hMap : ν.map R = μ.prod ((η.prod η).map F) :=
    map_orderedGaussianProjectionProjectorGeometryLaw_offDiagonal Q hQ rs hrs j
  change (ν (R ⁻¹' (E ×ˢ B))).toReal = _
  rw [← Measure.map_apply hR (hE.prod hB), hMap, ← measureReal_def, measureReal_prod_prod]
  congr 1
  change (((η.prod η).map F) B).toReal = _
  rw [Measure.map_apply hF hB]
  exact real_circularGaussian_prod_mul_conj_complexPart_tail imag t

set_option maxHeartbeats 9000000 in
theorem tendsto_eigenlineProjector_offDiagonalPart_tail [PseudoMetrizableSpace X]
    {K : Type*} [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K]
    [DiscreteMeasurableSpace K]
    (P : ℕ → ProbabilityMeasure (X × (ℕ × ℕ → I → ℂ)))
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ a ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), a.2 ∈ unitGramCovariances I)
    (hWeak : Tendsto P atTop (𝓝 (orderedGaussianProjectionProjectorGeometryLaw Q)))
    {c : X → K} (hc : Continuous c) (E : Set K)
    (rs : ℕ × ℕ) (hrs : rs.1 ≠ rs.2) (j : I) (imag : Bool) (t : ℝ) :
    Tendsto (fun n ↦ (P n : Measure (X × (ℕ × ℕ → I → ℂ))).real
      {p | c p.1 ∈ E ∧ t < complexPart imag (p.2 rs j)}) atTop
      (𝓝 (((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst).real (c ⁻¹' E) *
        (if 0 ≤ t then Real.exp (-(2 * t)) / 2 else 1 - Real.exp (2 * t) / 2))) := by
  let A := X × (ℕ × ℕ → I → ℂ)
  let ν : Measure A := orderedGaussianProjectionProjectorGeometryLaw Q
  let U := eigenlineProjectorThresholdLabel c (fun _ : Fin 1 ↦ rs) (fun _ ↦ j) (fun _ ↦ imag) (fun _ ↦ t)
  let B : Set (K × (Fin 1 → Bool)) := E ×ˢ {v | v 0 = true}
  have hU : Measurable U := measurable_eigenlineProjectorThresholdLabel hc.measurable _ _ _ _
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hEq : U ⁻¹' B = {p : A | c p.1 ∈ E ∧ t < complexPart imag (p.2 rs j)} := by
    ext p
    change (c p.1 ∈ E ∧ decide (t < complexPart imag (p.2 rs j)) = true) ↔
      (c p.1 ∈ E ∧ t < complexPart imag (p.2 rs j))
    exact ⟨fun h ↦ ⟨h.1, of_decide_eq_true h.2⟩, fun h ↦ ⟨h.1, decide_eq_true h.2⟩⟩
  have h := (tendsto_eigenlineProjectorThresholdLabel_of_weak P Q hQ hWeak hc
    (fun _ : Fin 1 ↦ rs) (fun _ ↦ j) (fun _ ↦ imag) (fun _ ↦ Or.inr hrs) (fun _ ↦ t)).1.tendsto_at B
  change Tendsto (fun n ↦ ((P n : Measure A).map U).real B) atTop (𝓝 ((ν.map U).real B)) at h
  have hReal (μ : Measure A) : (μ.map U).real B = μ.real (U ⁻¹' B) :=
    congrArg ENNReal.toReal (Measure.map_apply hU hB)
  simp_rw [hReal, hEq] at h
  have hLimit := real_orderedGaussianProjectionProjectorGeometryLaw_offDiagonalPart_tail
    Q hQ rs hrs j imag t (hc.measurable (MeasurableSet.of_discrete (s := E)))
  change ν.real {p | c p.1 ∈ E ∧ t < complexPart imag (p.2 rs j)} = _ at hLimit
  rw [hLimit] at h
  exact h

end NHBandPoisson
