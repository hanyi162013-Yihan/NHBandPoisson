module

public import NHBandPoisson.CanonicalScaledPairedShare
public import NHBandPoisson.PairedShareObservationNormalization

/-! Weak convergence of geometry jointly with the squared overlap gives
joint convergence of the two same-row marks. The limit conditionally
has the squared moduli of two correlated circular Gaussian variables. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace NHBandPoisson

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

def gaussianPairedShareWithGeometry (p : (X × ℝ) × (ℂ × ℂ)) : X × (ℝ × ℝ) :=
  (p.1.1, gaussianPairSquaredOverlapProjection p.1.2 p.2)

theorem continuous_gaussianPairedShareWithGeometry : Continuous (gaussianPairedShareWithGeometry (X := X)) := by
  unfold gaussianPairedShareWithGeometry gaussianPairSquaredOverlapProjection gaussianPairSquaredProjection gaussianPairProjection
  fun_prop

def canonicalPairedShareWithGeometry (n : ℕ) (p : (X × ℝ) × (Fin (n + 2) → ℂ)) : X × (ℝ × ℝ) :=
  (p.1.1, canonicalScaledPairedGaussianShare n p.1.2 p.2)

theorem measurable_canonicalPairedShareWithGeometry (n : ℕ) :
    Measurable (canonicalPairedShareWithGeometry (X := X) n) :=
  (measurable_fst.comp measurable_fst).prodMk ((measurable_canonicalScaledPairedGaussianShare n).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

variable [BorelSpace X] [SecondCountableTopology X]

def gaussianPairedShareWithGeometryLaw (Q : ProbabilityMeasure (X × ℝ)) : ProbabilityMeasure (X × (ℝ × ℝ)) :=
  observationLaw ((Q : Measure (X × ℝ)).prod (circularGaussianPair (1 / 2)))
    continuous_gaussianPairedShareWithGeometry.measurable

def finitePairedShareWithGeometryLaw (n : ℕ) (Q : ProbabilityMeasure (X × ℝ)) : ProbabilityMeasure (X × (ℝ × ℝ)) :=
  observationLaw ((Q : Measure (X × ℝ)).prod (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))))
    (measurable_canonicalPairedShareWithGeometry n)

set_option maxHeartbeats 2200000 in
theorem continuous_gaussianPairedShareWithGeometryLaw [PseudoMetrizableSpace X] :
    Continuous (gaussianPairedShareWithGeometryLaw (X := X)) := by
  let P := (⟨circularGaussianPair (1 / 2), inferInstance⟩ : ProbabilityMeasure (ℂ × ℂ))
  have h1 : Continuous (fun Q : ProbabilityMeasure (X × ℝ) ↦ Q.prod P) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)
  exact (ProbabilityMeasure.continuous_map continuous_gaussianPairedShareWithGeometry).comp h1

set_option maxHeartbeats 2600000 in
theorem tendsto_finitePairedShareWithGeometryLaw_of_overlap [PseudoMetrizableSpace X]
    (W : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (P : ℕ → ProbabilityMeasure (X × ℝ)) (Q : ProbabilityMeasure (X × ℝ))
    (hQ : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun n ↦ finitePairedShareWithGeometryLaw (W n) (P n)) atTop
      (𝓝 (gaussianPairedShareWithGeometryLaw Q)) := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric _
  let Ω n := (X × ℝ) × (Fin (W n + 2) → ℂ)
  let ν n := Measure.pi (fun _ : Fin (W n + 2) ↦ circularGaussian (1 / 2))
  let μ n : Measure (Ω n) := (P n : Measure (X × ℝ)).prod (ν n)
  have hμ n : IsProbabilityMeasure (μ n) := by dsimp [μ, ν]; infer_instance
  let R n (p : Ω n) := (p.1, gaussianFirstPair (W n) p.2)
  have hR n : Measurable (R n) := measurable_fst.prodMk ((continuous_gaussianFirstPair (W n)).measurable.comp measurable_snd)
  let F n (p : Ω n) := (p.1.1, canonicalPairedGaussianNumerators (W n) p.1.2 p.2)
  let D n (p : Ω n) := gaussianDirectionAverage p.2
  have hF n : Measurable (F n) := continuous_gaussianPairedShareWithGeometry.measurable.comp (hR n)
  have hD n : Measurable (D n) := (measurable_gaussianDirectionAverage _).comp measurable_snd
  have hRMap n : (μ n).map (R n) = (P n : Measure (X × ℝ)).prod (circularGaussianPair (1 / 2)) := by
    change ((P n : Measure (X × ℝ)).prod (ν n)).map (Prod.map id (gaussianFirstPair (W n))) = _
    rw [← Measure.map_prod_map _ _ measurable_id (continuous_gaussianFirstPair (W n)).measurable,
      Measure.map_id, show (ν n).map (gaussianFirstPair (W n)) = _ from map_circularGaussian_pi_gaussianFirstPair _ _]
  have hObs n : observationLaw (μ n) (hF n) = gaussianPairedShareWithGeometryLaw (P n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ n).map (gaussianPairedShareWithGeometry ∘ R n) = _
    rw [← Measure.map_map continuous_gaussianPairedShareWithGeometry.measurable (hR n), hRMap n]
    rfl
  have hNum : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 (gaussianPairedShareWithGeometryLaw Q)) :=
    (continuous_gaussianPairedShareWithGeometryLaw.continuousAt.tendsto.comp hQ).congr fun n ↦ (hObs n).symm
  have hFar (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (μ n).real {p | ε ≤ dist (D n p) 1}) atTop (𝓝 0) := by
    have h := (tendsto_real_gaussianDirectionAverage_far hε).comp ((tendsto_add_atTop_nat 2).comp hW)
    refine h.congr fun n ↦ ?_
    let B : Set (Fin (W n + 2) → ℂ) := {z | ε ≤ dist (gaussianDirectionAverage z) 1}
    have hB : MeasurableSet B := measurableSet_le measurable_const
      ((measurable_gaussianDirectionAverage _).dist measurable_const)
    change (ν n).real B = (μ n).real (Prod.snd ⁻¹' B)
    rw [← map_measureReal_apply measurable_snd hB,
      (measurePreserving_snd (μ := (P n : Measure (X × ℝ))) (ν := ν n)).map_eq]
  exact tendsto_normalizePairWithGeometry_of_constant_denominator μ hF hD hNum hFar

end NHBandPoisson
