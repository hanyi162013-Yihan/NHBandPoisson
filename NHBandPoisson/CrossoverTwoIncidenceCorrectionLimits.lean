module

public import NHBandPoisson.CrossoverDoubleCorrectionTubeIntegral
public import NHBandPoisson.CrossoverFrozenRegressionProbability

/-! For a cubic term with two incidences in a row, both the
one-correction and two-correction contributions vanish in probability. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder Topology

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n + 1)
local notation "I[" k "]" => Fin k × Fin 2
local notation "Z[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "A[" k "," n "]" => (Fin n → HermitianMatrixCoordinates k) × (Fin n → ℝ)

set_option maxHeartbeats 14000000 in
theorem tendsto_measure_crossoverTwoIncidenceCorrections
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ᶠ i in atTop, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (θ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (θ i)]
    (frozen : ∀ i, Ω i → A[k,n i])
    (hFrozen : ∀ i, MeasurePreserving (frozen i) (θ i)
      ((ginibreFrameHierarchicalLaw (n i) (q i) (W i)
        (ginibreCyclicComplexRowCovariance_bounds (hq i) hδ (hBulk i) (hW i) (n i)).1 k).prod
          (ginibreScalarTangentFreeLaw (n i) (q i) (W i))))
    (u : ∀ i, Ω i → J[n i] → ℝ) (hu : ∀ i j, Measurable (fun p ↦ u i p j))
    (hu₂ : ∀ i j, MemLp (fun p ↦ u i p j) 2 (θ i))
    {U : ℝ} (hU : ∀ i j, (∫ p, (u i p j) ^ 2 ∂θ i) ≤ U)
    (e : ∀ i, J[n i] → J[n i]) (f : ∀ i, Equiv.Perm J[n i]) (b c : I[k])
    {ε : ℝ} (hε : 0 < ε) :
    let K (i : ℕ) := ginibreCyclicComplexRowCovariance (n i) (q i) (W i)
    let μ (i : ℕ) := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) (K i))
    let Δ (i : ℕ) (p : Ω i × Z[k,n i]) (j : J[n i]) (d : I[k]) :=
      crossoverCoupledShearSiteCorrection (K i) (frozen i p.1).2 (frozen i p.1).1
        (Real.sqrt (W i)) p.2 j d
    let F (i : ℕ) (p : Ω i × Z[k,n i]) :=
      (∑ j, u i p.1 j * Δ i p (e i j) b *
        (Real.sqrt (W i) * crossoverUnrestrictedShearComponents p.2 c (f i j))) / Real.sqrt (W i)
    let G (i : ℕ) (p : Ω i × Z[k,n i]) :=
      (∑ j, u i p.1 j * Δ i p (e i j) b * Δ i p (f i j) c) / Real.sqrt (W i)
    Tendsto (fun i ↦ (θ i).prod (μ i) {p | ε ≤ |F i p|}) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ (θ i).prod (μ i) {p | ε ≤ |G i p|}) atTop (𝓝 0) := by
  intro K μ Δ F G
  have hμ (i : ℕ) : IsProbabilityMeasure (μ i) := by unfold μ gaussianProperComplex; infer_instance
  have hΔ (i : ℕ) (j : J[n i]) (d : I[k]) : Measurable (fun p ↦ Δ i p j d) :=
    (measurable_crossoverCoupledShearSiteCorrection (K i) (Real.sqrt (W i)) j d).comp
      (((hFrozen i).measurable.comp measurable_fst).prodMk measurable_snd)
  have hX (i : ℕ) (j : J[n i]) : Measurable (fun z : Z[k,n i] ↦
      Real.sqrt (W i) * crossoverUnrestrictedShearComponents z c j) :=
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : J[n i] ↦ ℝ) j).continuous.measurable.comp
      ((measurable_pi_apply c).comp (continuous_crossoverUnrestrictedShearComponents k (n i)).measurable))).const_mul _
  have hF (i : ℕ) : Measurable (F i) := by
    apply Measurable.div_const _ _
    apply Finset.measurable_sum
    intro j _
    exact (((hu i j).comp measurable_fst).mul (hΔ i (e i j) b)).mul ((hX i (f i j)).comp measurable_snd)
  have hG (i : ℕ) : Measurable (G i) := by
    apply Measurable.div_const _ _
    apply Finset.measurable_sum
    intro j _
    exact (((hu i j).comp measurable_fst).mul (hΔ i (e i j) b)).mul (hΔ i (f i j) c)
  have hu₁ (i : ℕ) (j : J[n i]) : Integrable (fun p ↦ u i p j) (θ i) := (hu₂ i j).integrable (by norm_num)
  have hAbs (i : ℕ) (j : J[n i]) : (∫ p, |u i p j| ∂θ i) ≤ (U + 1) / 2 := by
    have hSq := (memLp_two_iff_integrable_sq (hu₂ i j).aestronglyMeasurable).mp (hu₂ i j)
    calc
      _ ≤ ∫ p, ((u i p j) ^ 2 + 1) / 2 ∂θ i := by
        apply integral_mono (hu₁ i j).abs ((hSq.add (integrable_const _)).div_const _)
        intro p
        change |u i p j| ≤ ((u i p j) ^ 2 + 1) / 2
        nlinarith only [sq_nonneg (|u i p j| - 1), sq_abs (u i p j)]
      _ = ((∫ p, (u i p j) ^ 2 ∂θ i) + 1) / 2 := by
        rw [integral_div, integral_add hSq (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add_left (hU i j) 1) (by norm_num)
  refine ⟨tendsto_measure_crossoverFrozenRegression hδ hδ' k n q W hq hBulk hW hWide hWidth θ μ
      frozen hFrozen F hF ?_ hε,
    tendsto_measure_crossoverFrozenRegression hδ hδ' k n q W hq hBulk hW hWide hWidth θ μ
      frozen hFrozen G hG ?_ hε⟩
  · intro T
    obtain ⟨C, _, hTube⟩ := exists_lintegral_crossoverSameRowCorrection_on_tube_le hδ hδ' hk T
    refine ⟨C * (1 + U), ?_⟩
    filter_upwards [hn] with i hi
    exact hTube (hq i) (hBulk i) hi (hW i) (e i) (f i) b c (θ i) (frozen i) (hFrozen i).measurable
      (u i) (hu i) (hu₂ i) (hU i)
  · intro T
    obtain ⟨C, _, hTube⟩ := exists_lintegral_crossoverDoubleCorrection_on_tube_le hδ hδ' hk T
    refine ⟨C * ((U + 1) / 2), ?_⟩
    filter_upwards [hn] with i hi
    exact hTube (hq i) (hBulk i) hi (hW i) (e i) (f i) b c (θ i) (frozen i) (hFrozen i).measurable
      (u i) (hu i) (hu₁ i) (hAbs i)

end NHBandPoisson
