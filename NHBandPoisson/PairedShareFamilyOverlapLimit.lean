module

public import NHBandPoisson.DistinctBlockPairedShareKernel
public import NHBandPoisson.PairedShareFamilyNormalization

/-! A finite product of finite-width paired-share kernels converges
jointly with invariant geometry and the entire vector of overlaps. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

def gaussianPairedFamilyWithGeometry (p : (X × (I → ℝ)) × (I → ℂ × ℂ)) : X × (I → ℝ × ℝ) :=
  (p.1.1, fun j ↦ gaussianPairSquaredOverlapProjection (p.1.2 j) (p.2 j))

theorem continuous_gaussianPairedFamilyWithGeometry : Continuous (gaussianPairedFamilyWithGeometry (I := I) (X := X)) := by
  apply (continuous_fst.comp continuous_fst).prodMk
  apply continuous_pi
  intro j
  change Continuous (fun p : (X × (I → ℝ)) × (I → ℂ × ℂ) ↦ gaussianPairSquaredOverlapProjection (p.1.2 j) (p.2 j))
  unfold gaussianPairSquaredOverlapProjection gaussianPairSquaredProjection gaussianPairProjection
  fun_prop

variable [BorelSpace X] [SecondCountableTopology X] [PseudoMetrizableSpace X]

def gaussianPairedShareFamilyWithGeometryLaw (Q : ProbabilityMeasure (X × (I → ℝ))) :
    ProbabilityMeasure (X × (I → ℝ × ℝ)) :=
  observationLaw ((Q : Measure (X × (I → ℝ))).prod (Measure.pi (fun _ : I ↦ circularGaussianPair (1 / 2))))
    continuous_gaussianPairedFamilyWithGeometry.measurable

theorem continuous_gaussianPairedShareFamilyWithGeometryLaw :
    Continuous (gaussianPairedShareFamilyWithGeometryLaw (I := I) (X := X)) := by
  let K : ProbabilityMeasure (I → ℂ × ℂ) := ⟨Measure.pi (fun _ : I ↦ circularGaussianPair (1 / 2)), inferInstance⟩
  have hProd : Continuous (fun Q : ProbabilityMeasure (X × (I → ℝ)) ↦ Q.prod K) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)
  exact (ProbabilityMeasure.continuous_map continuous_gaussianPairedFamilyWithGeometry).comp hProd

set_option maxHeartbeats 3800000 in
theorem tendsto_finitePairedShareFamilyWithGeometryLaw_of_overlap
    (W : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (P : ℕ → ProbabilityMeasure (X × (I → ℝ))) (Q : ProbabilityMeasure (X × (I → ℝ)))
    (hQ : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun n ↦ finitePairedShareFamilyWithGeometryLaw (W n) (P n)) atTop
      (𝓝 (gaussianPairedShareFamilyWithGeometryLaw Q)) := by
  classical
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric _
  let Ω n := (X × (I → ℝ)) × (I → Fin (W n + 2) → ℂ)
  let γ n := Measure.pi (fun _ : Fin (W n + 2) ↦ circularGaussian (1 / 2))
  let ν n := Measure.pi (fun _ : I ↦ γ n)
  let μ n : Measure (Ω n) := (P n : Measure (X × (I → ℝ))).prod (ν n)
  have hμ n : IsProbabilityMeasure (μ n) := by dsimp [μ, ν, γ]; infer_instance
  let T n (z : I → Fin (W n + 2) → ℂ) j := gaussianFirstPair (W n) (z j)
  let R n (p : Ω n) := (p.1, T n p.2)
  let F n (p : Ω n) := (p.1.1, fun j ↦ canonicalPairedGaussianNumerators (W n) (p.1.2 j) (p.2 j))
  let D n (p : Ω n) j := gaussianDirectionAverage (p.2 j)
  have hT n : MeasurePreserving (T n) (ν n) (Measure.pi (fun _ : I ↦ circularGaussianPair (1 / 2))) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨(continuous_gaussianFirstPair (W n)).measurable,
      map_circularGaussian_pi_gaussianFirstPair _ _⟩
  have hR n : MeasurePreserving (R n) (μ n) ((P n : Measure (X × (I → ℝ))).prod
      (Measure.pi (fun _ : I ↦ circularGaussianPair (1 / 2)))) :=
    (MeasurePreserving.id _).prod (hT n)
  have hF n : Measurable (F n) := continuous_gaussianPairedFamilyWithGeometry.measurable.comp (hR n).measurable
  have hD n : Measurable (D n) := Measurable.of_eval fun j ↦ (measurable_gaussianDirectionAverage _).comp
    ((measurable_pi_apply j).comp measurable_snd)
  have hObs n : observationLaw (μ n) (hF n) = gaussianPairedShareFamilyWithGeometryLaw (P n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ n).map (gaussianPairedFamilyWithGeometry ∘ R n) = _
    rw [← Measure.map_map continuous_gaussianPairedFamilyWithGeometry.measurable (hR n).measurable, (hR n).map_eq]
    rfl
  have hNum : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 (gaussianPairedShareFamilyWithGeometryLaw Q)) :=
    (continuous_gaussianPairedShareFamilyWithGeometryLaw.continuousAt.tendsto.comp hQ).congr fun n ↦ (hObs n).symm
  have hFar (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {p | ε ≤ dist (D n p) (fun _ ↦ 1)}) atTop (𝓝 0) := by
    let E n (j : I) : Set (Ω n) := {p | ε ≤ dist (D n p j) 1}
    have hEach j : Tendsto (fun n ↦ (μ n).real (E n j)) atTop (𝓝 0) := by
      have h := (tendsto_real_gaussianDirectionAverage_far hε).comp ((tendsto_add_atTop_nat 2).comp hW)
      refine h.congr fun n ↦ ?_
      let B : Set (Fin (W n + 2) → ℂ) := {z | ε ≤ dist (gaussianDirectionAverage z) 1}
      have hB : MeasurableSet B := measurableSet_le measurable_const
        ((measurable_gaussianDirectionAverage _).dist measurable_const)
      have hE : MeasurePreserving (fun p : Ω n ↦ p.2 j) (μ n) (γ n) :=
        (measurePreserving_eval (fun _ : I ↦ γ n) j).comp measurePreserving_snd
      change (γ n).real B = (μ n).real ((fun p : Ω n ↦ p.2 j) ⁻¹' B)
      rw [← map_measureReal_apply hE.measurable hB, hE.map_eq]
    have hSum : Tendsto (fun n ↦ ∑ j, (μ n).real (E n j)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ ↦ hEach j)
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hSum
    refine Eventually.of_forall fun n ↦ (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (E n))
    intro p hp
    change ε ≤ dist (D n p) (fun _ ↦ 1) at hp
    by_contra h
    apply (not_lt_of_ge hp)
    apply (dist_pi_lt_iff hε).mpr
    intro j
    exact lt_of_not_ge fun hFar ↦ h (mem_iUnion.mpr ⟨j, hFar⟩)
  exact tendsto_normalizePairedFamilyWithGeometry μ hF hD hNum hFar

end NHBandPoisson
