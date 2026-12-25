module

public import NHBandPoisson.OrderedEigenlineProjectorThresholds
public import NHBandPoisson.SphericalProjectorEntryTail
public import NHBandPoisson.SphericalProjectorDiagonalLaw

/-! At fixed width at least two, the real diagonal and both off-diagonal
parts give almost surely continuous threshold readouts of the full projector law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {d k : ℕ}
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [PseudoMetrizableSpace X]

set_option maxHeartbeats 6500000 in
theorem ae_fixedWidthEigenlineProjectorWithGeometryLaw_part_ne
    (Q : ProbabilityMeasure (X × FixedWidthProjectorState (d + 2) k))
    (hQ : ∀ᵐ p ∂(Q : Measure (X × FixedWidthProjectorState (d + 2) k)), p.2 ∈ fixedWidthUnitProjectorStates (d + 2) k)
    (rs : Fin (d + 2) × Fin (d + 2)) (j : Fin k) (imag : Bool)
    (hPart : imag = false ∨ rs.1 ≠ rs.2) (t : ℝ) :
    ∀ᵐ p ∂(fixedWidthEigenlineProjectorWithGeometryLaw Q :
      Measure (X × (Fin (d + 2) × Fin (d + 2) → Fin k → ℂ))),
      complexPart imag (p.2 rs j) ≠ t := by
  let W := d + 2
  let A := X × (Fin W × Fin W → Fin k → ℂ)
  let ν : Measure A := fixedWidthEigenlineProjectorWithGeometryLaw Q
  let μ : Measure X := Q.map Prod.fst
  let R (p : A) := (p.1, fun rs ↦ p.2 rs j)
  have hR : Measurable R := measurable_fst.prodMk (measurable_pi_iff.mpr fun rs ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply rs).comp measurable_snd))
  have hMap : ν.map R = μ.prod (sphericalProjectorLaw W) :=
    map_fixedWidthEigenlineProjectorWithGeometryLaw_eigenline (by omega) Q hQ j
  have hAtom : ∀ᵐ p ∂sphericalProjectorLaw W, complexPart imag (p rs) ≠ t := by
    by_cases hOff : rs.1 ≠ rs.2
    · exact ae_sphericalProjectorLaw_offDiagonalPart_ne rs hOff imag t
    have hRe := hPart.resolve_right hOff
    have hDiag : rs = (rs.1, rs.1) := Prod.ext rfl (not_ne_iff.mp hOff).symm
    rw [hRe, hDiag]
    exact ae_sphericalProjectorLaw_diagonalReal_ne rs.1 t
  have h : ∀ᵐ p ∂ν.map R, complexPart imag (p.2 rs) ≠ t := by
    rw [hMap]
    exact (measurePreserving_snd (μ := μ) (ν := sphericalProjectorLaw W)).quasiMeasurePreserving.ae hAtom
  exact ae_of_ae_map hR.aemeasurable h

set_option maxHeartbeats 10500000 in
theorem tendsto_fixedWidthEigenlineProjectorThresholdLabel_of_weak
    {K : Type*} [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K]
    [DiscreteMeasurableSpace K]
    (P : ℕ → ProbabilityMeasure (X × (Fin (d + 2) × Fin (d + 2) → Fin k → ℂ)))
    (Q : ProbabilityMeasure (X × FixedWidthProjectorState (d + 2) k))
    (hQ : ∀ᵐ p ∂(Q : Measure (X × FixedWidthProjectorState (d + 2) k)), p.2 ∈ fixedWidthUnitProjectorStates (d + 2) k)
    (hWeak : Tendsto P atTop (𝓝 (fixedWidthEigenlineProjectorWithGeometryLaw Q)))
    {c : X → K} (hc : Continuous c) {u : ℕ} (rs : Fin u → Fin (d + 2) × Fin (d + 2))
    (i : Fin u → Fin k) (imag : Fin u → Bool) (hPart : ∀ j, imag j = false ∨ (rs j).1 ≠ (rs j).2) (b : Fin u → ℝ) :
    let Y := X × (Fin (d + 2) × Fin (d + 2) → Fin k → ℂ)
    let U := eigenlineProjectorThresholdLabel c rs i imag b
    let hU := measurable_eigenlineProjectorThresholdLabel hc.measurable rs i imag b
    let ν : Measure Y := fixedWidthEigenlineProjectorWithGeometryLaw Q
    TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E) (fun E ↦ (ν.map U).real E) atTop ∧
    ∀ E : Set (K × (Fin u → Bool)), 0 < ν.real (U ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (U ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y) (measurable_id.prodMk hU) (U ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E))) := by
  intro Y U hU ν
  let D (p : Y) := (p.1, eigenlineProjectorPartReadout rs i imag p.2)
  have hD : Continuous D := continuous_fst.prodMk
    ((continuous_eigenlineProjectorPartReadout rs i imag).comp continuous_snd)
  have hAtom : ∀ᵐ p ∂ν, ∀ j, (D p).2 0 j ≠ b j :=
    ae_all_iff.mpr fun j ↦ ae_fixedWidthEigenlineProjectorWithGeometryLaw_part_ne
      Q hQ (rs j) (i j) (imag j) (hPart j) (b j)
  have hC : ∀ᵐ p ∂ν, ContinuousAt U p := by
    filter_upwards [hAtom] with p hp
    have h := (hc.comp continuous_fst).continuousAt.prodMk
      ((continuousAt_orderedEigenlineRowThresholds (fun _ ↦ 0) id b hp).comp continuous_snd.continuousAt)
    exact h.comp hD.continuousAt
  exact tendsto_discreteLabelLaw_of_ae_continuous P _ hWeak hU hC

end NHBandPoisson
