module

public import NHBandPoisson.CrossoverFrozenShearTightness
public import NHBandPoisson.CrossoverTubeProbability

/-! At critical width the inverse-square-root frozen-tube estimates
give probability convergence under any product readout of the frozen law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Topology

namespace NHBandPoisson

local notation "A[" k "," n "]" => (Fin n → HermitianMatrixCoordinates k) × (Fin n → ℝ)

theorem tendsto_measure_crossoverFrozenRegression
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    {Ω Z : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Z i)]
    (θ : ∀ i, Measure (Ω i)) (μ : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (μ i)]
    (frozen : ∀ i, Ω i → A[k,n i])
    (hFrozen : ∀ i, MeasurePreserving (frozen i) (θ i)
      ((ginibreFrameHierarchicalLaw (n i) (q i) (W i)
        (ginibreCyclicComplexRowCovariance_bounds (hq i) hδ (hBulk i) (hW i) (n i)).1 k).prod
          (ginibreScalarTangentFreeLaw (n i) (q i) (W i))))
    (F : ∀ i, Ω i × Z i → ℝ) (hF : ∀ i, Measurable (F i))
    (hTube : ∀ T : ℝ, ∃ C : ℝ, ∀ᶠ i in atTop,
      (∫⁻ p, if crossoverFrozenShearTransferHeight (frozen i p.1) ≤ T then ENNReal.ofReal |F i p|
        else 0 ∂(θ i).prod (μ i)) ≤ ENNReal.ofReal (C / Real.sqrt (W i)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (θ i).prod (μ i) {p | ε ≤ |F i p|}) atTop (𝓝 0) := by
  let Λ (i : ℕ) := (θ i).prod (μ i)
  let H (i : ℕ) (p : Ω i × Z i) := crossoverFrozenShearTransferHeight (frozen i p.1)
  have hH (i : ℕ) : Measurable (H i) :=
    measurable_crossoverFrozenShearTransferHeight.comp ((hFrozen i).measurable.comp measurable_fst)
  refine tendsto_measure_crossoverError_of_tube Λ H F hH hF ?_ ?_ hε
  · intro η hη
    obtain ⟨T, hT⟩ := exists_uniform_crossoverFrozenShearTransferHeight_tube (M := M) hδ hδ' k hη
    refine ⟨T, ?_⟩
    filter_upwards [hWidth] with i hi
    let S : Set A[k,n i] := {p | T < crossoverFrozenShearTransferHeight p}
    have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_crossoverFrozenShearTransferHeight
    have hProj : MeasurePreserving Prod.fst (Λ i) (θ i) := measurePreserving_fst
    rw [show {p : Ω i × Z i | T < H i p} = (frozen i ∘ Prod.fst) ⁻¹' S from rfl,
      ((hFrozen i).comp hProj).measure_preimage hS.nullMeasurableSet]
    exact hT (hq i) (hBulk i) (hW i) hi
  · intro T
    obtain ⟨C, hC⟩ := hTube T
    have hZero : Tendsto (fun i ↦ C / Real.sqrt (W i)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWide)).const_mul C
    have hMajor : Tendsto (fun i ↦ ENNReal.ofReal (C / Real.sqrt (W i))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hZero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajor
      (Eventually.of_forall fun _ ↦ zero_le) hC

end NHBandPoisson
