module

public import NHBandPoisson.CrossoverHigherRowTubeIntegral
public import NHBandPoisson.CrossoverFrozenRegressionProbability

/-! The one-correction term with a pair in a higher row vanishes
in probability under the actual unweighted frozen law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Topology

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n + 1)
local notation "I[" k "]" => Fin k × Fin 2
local notation "Z[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "A[" k "," n "]" => (Fin n → HermitianMatrixCoordinates k) × (Fin n → ℝ)

set_option maxHeartbeats 12000000 in
theorem tendsto_measure_crossoverHigherRowCorrection
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k h : ℕ} (hk : 0 < k)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop)
    (hn : ∀ᶠ i in atTop, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    (e : ∀ i, J[n i] → J[n i]) (f g : ∀ i, Equiv.Perm J[n i])
    (b : I[k]) (c d : I[h]) (hcd : c ≠ d) {ε : ℝ} (hε : 0 < ε) :
    let K (i : ℕ) := ginibreCyclicComplexRowCovariance (n i) (q i) (W i)
    let hK (i : ℕ) := (ginibreCyclicComplexRowCovariance_bounds (hq i) hδ (hBulk i) (hW i) (n i)).1
    let θ (i : ℕ) := (ginibreFrameHierarchicalLaw (n i) (q i) (W i) (hK i) k).prod
      (ginibreScalarTangentFreeLaw (n i) (q i) (W i))
    let μ (i : ℕ) := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) (K i))
    let ν (i : ℕ) := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := h) (K i))
    let F (i : ℕ) (p : A[k,n i] × (Z[k,n i] × Z[h,n i])) :=
      crossoverHigherRowCorrectionSum (K i) (Real.sqrt (W i)) (e i) (f i) (g i) b c d p /
        Real.sqrt (W i)
    Tendsto (fun i ↦ (θ i).prod ((μ i).prod (ν i)) {p | ε ≤ |F i p|}) atTop (𝓝 0) := by
  intro K hK θ μ ν F
  have hF (i : ℕ) : Measurable (F i) :=
    (measurable_crossoverHigherRowCorrectionSum (K i) (Real.sqrt (W i)) (e i) (f i) (g i) b c d).div_const _
  have hMu (i : ℕ) : IsProbabilityMeasure (μ i) := by unfold μ gaussianProperComplex; infer_instance
  have hNu (i : ℕ) : IsProbabilityMeasure (ν i) := by unfold ν gaussianProperComplex; infer_instance
  let σ (i : ℕ) := (μ i).prod (ν i)
  have hσ (i : ℕ) : IsProbabilityMeasure (σ i) := Measure.prod.instIsProbabilityMeasure (μ i) (ν i)
  refine tendsto_measure_crossoverFrozenRegression hδ hδ' k n q W hq hBulk hW hWide hWidth
    θ σ (fun _ ↦ id) (fun i ↦ MeasurePreserving.id (θ i)) F hF ?_ hε
  intro T
  obtain ⟨C, _, hTube⟩ := exists_lintegral_crossoverHigherRowCorrection_on_tube_le hδ hδ' hk T
  refine ⟨C, ?_⟩
  filter_upwards [hn] with i hi
  let _ : IsProbabilityMeasure (ginibreScalarTangentFreeLaw (n i) (q i) (W i)) := by
    rw [← map_crossoverCoupledFreeDiagonal_eq_freeLaw (n i) (q i) (W i)]
    let _ : IsProbabilityMeasure (quadraticRingReferenceGaussian (q i) (W i) (n i + 1)) := by
      unfold quadraticRingReferenceGaussian
      infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (measurable_crossoverCoupledFreeDiagonal (n i)).aemeasurable).mpr
      inferInstance
  let _ : IsProbabilityMeasure (θ i) := by unfold θ; infer_instance
  exact hTube (hq i) (hBulk i) hi (hW i) (e i) (f i) (g i) b c d hcd (θ i)

end NHBandPoisson
