module

public import PeriodicBands.SelectivePairSampling
public import PeriodicBands.BoundedComplexPairSeparation
public import PeriodicBands.MaskedComplexPairProjection
public import PeriodicBands.EventSelectorSampling
public import PeriodicBands.BadEventIntegralBound

/-! # Exponential projection concentration for genuinely complex original entries -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4 Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem complex_projection_concentration_from_pairs {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hp : 0 < (μ.prod μ).real {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ M})
    (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (b : κ → ℂ) :
    let p := (μ.prod μ).real {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ M}
    let S := ∑ i, ∑ j, ‖T i j‖ ^ 2
    (Measure.pi (fun _ : ι => μ)).real
      {z | (∑ i, ‖(T *ᵥ z) i + b i‖ ^ 2) ≤ (δ ^ 2 * p / 32) * S} ≤
      2 * Real.exp (-(realProjectionFailureRate 1 1 * (δ / (2 * M)) ^ 2 * p / 2) * S) +
        Real.exp (-(p ^ 2 / 2) * S) := by
  classical
  let D := {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ M}
  have hD : MeasurableSet D := by
    change MeasurableSet ({q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖} ∩ {q : ℂ × ℂ | ‖q.1 - q.2‖ ≤ M})
    exact (measurableSet_le measurable_const (measurable_fst.sub measurable_snd).norm).inter
      (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const)
  have hSymm : Prod.swap ⁻¹' D = D := by
    ext q
    change (δ ≤ ‖q.2 - q.1‖ ∧ ‖q.2 - q.1‖ ≤ M) ↔ (δ ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ M)
    rw [norm_sub_rev q.2 q.1]
  let p := eventSelectorParameter (μ.prod μ) D
  let S := ∑ i, ∑ j, ‖T i j‖ ^ 2
  let μA := Measure.pi (fun _ : ι => μ.prod μ)
  let μF := EllipticLaw.subsetSamplingMeasure (ι := ι) fairChoiceParameter
  have hMP := selective_complex_pair_vector_sample_measurePreserving (ι := ι) μ D hD hSymm
  let E₀ : Set (ι → ℂ) := {z | (∑ i, ‖(T *ᵥ z) i + b i‖ ^ 2) ≤ (δ ^ 2 * (p : ℝ) / 32) * S}
  have hE₀ : MeasurableSet E₀ := by
    apply measurableSet_le
    · simp only [Matrix.mulVec, dotProduct]
      fun_prop
    · fun_prop
  let E := (selectiveComplexPairVectorSample (ι := ι) D) ⁻¹' E₀
  have hE : MeasurableSet E := hMP.measurable hE₀
  let q : (ι → ℂ × ℂ) → ℝ := fun x => μF.real {ε | (x, ε) ∈ E}
  have hq : Integrable q μA := section_probability_integrable μA μF hE
  let σ := fun x : ι → ℂ × ℂ => fun j => eventSelector D (x j)
  let Bad₀ : Set (ι → Bool) := {σ | (∑ i, ∑ j, ‖complexSelectedColumns T σ i j‖ ^ 2) ≤ (p : ℝ) * S / 2}
  have hBad₀ : MeasurableSet Bad₀ := (Set.toFinite _).measurableSet
  let Bad := σ ⁻¹' Bad₀
  have hSel := event_selector_vector_measurePreserving (ι := ι) (μ.prod μ) D hD
  have hBad : MeasurableSet Bad := hSel.measurable hBad₀
  let c := realProjectionFailureRate 1 1 * (δ / (2 * M)) ^ 2
  have hc : 0 < c := mul_pos (realProjectionFailureRate_pos 1 (by norm_num)) (sq_pos_of_pos (by positivity))
  let C := 2 * Real.exp (-(c * (p : ℝ) / 2) * S)
  have hGood : ∀ᵐ x ∂μA, x ∉ Bad → q x ≤ C := by
    apply ae_of_all
    intro x hx
    let S' := ∑ i, ∑ j, ‖complexSelectedColumns T (σ x) i j‖ ^ 2
    have hRet : (p : ℝ) * S / 2 ≤ S' := le_of_not_ge hx
    have hBounds (j : ι) (hj : σ x j = true) : δ ≤ ‖(x j).1 - (x j).2‖ ∧ ‖(x j).1 - (x j).2‖ ≤ M := by
      have hj' : x j ∈ D := by simpa [σ, eventSelector] using hj
      exact hj'
    have hRead (ε : ι → Bool) : selectiveComplexPairVectorSample D (x, ε) =
        maskedPairValue (σ x) (fun j => (x j).1) (fun j => (x j).2) ε := by
      funext j
      by_cases hj : x j ∈ D <;> simp [selectiveComplexPairVectorSample, selectiveComplexPairSample,
        maskedPairValue, σ, eventSelector, hj]
    have hSmall := masked_complex_pair_projection_small_ball T hT (σ x)
      (fun j => (x j).1) (fun j => (x j).2) b hδ hM
      (fun j hj => (hBounds j hj).1) (fun j hj => (hBounds j hj).2)
    have hSub : {ε : ι → Bool | (x, ε) ∈ E} ⊆
        {ε : ι → Bool | (∑ i, ‖(T *ᵥ maskedPairValue (σ x) (fun j => (x j).1) (fun j => (x j).2) ε) i + b i‖ ^ 2) ≤
          (δ ^ 2 / 16) * S'} := by
      intro ε hε
      change (∑ i, ‖(T *ᵥ selectiveComplexPairVectorSample D (x, ε)) i + b i‖ ^ 2) ≤ _ at hε
      rw [hRead] at hε
      exact hε.trans (by nlinarith [mul_le_mul_of_nonneg_left hRet (by positivity : (0 : ℝ) ≤ δ ^ 2 / 16)])
    have hQ : q x ≤ 2 * Real.exp (-c * S') :=
      (measureReal_mono (μ := μF) (h₂ := measure_ne_top _ _) hSub).trans hSmall
    apply hQ.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hScale := mul_le_mul_of_nonneg_left hRet hc.le
    nlinarith
  have hAverage := integral_le_constant_add_bad_probability μA q hq Bad hBad
    (by dsimp [C]; positivity) (ae_of_all _ (fun _ => measureReal_le_one)) hGood
  have hBadEq := congrArg ENNReal.toReal (hSel.measure_preimage hBad₀.nullMeasurableSet)
  change μA.real Bad = (EllipticLaw.subsetSamplingMeasure p).real Bad₀ at hBadEq
  have hBadBound : μA.real Bad ≤ Real.exp (-((p : ℝ) ^ 2 / 2) * S) := by
    rw [hBadEq]
    exact original_selector_retains_complex_column_energy T hT p
  have hOrig := congrArg ENNReal.toReal (hMP.measure_preimage hE₀.nullMeasurableSet)
  change (μA.prod μF).real E = (Measure.pi (fun _ : ι => μ)).real E₀ at hOrig
  change (Measure.pi (fun _ : ι => μ)).real E₀ ≤ C + Real.exp (-((p : ℝ) ^ 2 / 2) * S)
  rw [← hOrig, product_event_real_eq_integral_sections μA μF hE]
  change (∫ x, q x ∂μA) ≤ _
  exact hAverage.trans (add_le_add le_rfl hBadBound)

theorem centered_complex_entry_projection_contraction (L : CenteredUnitLaw) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      ∀ (κ ι : Type) [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι],
        ∀ T : Matrix κ ι ℂ, ‖T‖ ≤ 1 → ∀ b : κ → ℂ,
        (Measure.pi (fun _ : ι => L.law)).real
          {z | (∑ i, ‖(T *ᵥ z) i + b i‖ ^ 2) ≤ a * ∑ i, ∑ j, ‖T i j‖ ^ 2} ≤
          3 * Real.exp (-c * ∑ i, ∑ j, ‖T i j‖ ^ 2) := by
  obtain ⟨δ, M, hδ, hM, hp⟩ := centered_complex_bounded_pair_separation L
  let p := (L.law.prod L.law).real {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ M}
  let c₁ := realProjectionFailureRate 1 1 * (δ / (2 * M)) ^ 2 * p / 2
  let c₂ := p ^ 2 / 2
  have hp' : 0 < p := hp
  have hc₁ : 0 < c₁ := by
    have hRate := realProjectionFailureRate_pos 1 (by norm_num : (0 : ℝ) < 1)
    dsimp only [c₁]
    positivity
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  refine ⟨δ ^ 2 * p / 32, min c₁ c₂, by positivity, lt_min hc₁ hc₂, ?_⟩
  intro κ ι _ _ _ _ T hT b
  have hRaw := complex_projection_concentration_from_pairs L.law hδ hM hp T hT b
  apply hRaw.trans
  let S := ∑ i, ∑ j, ‖T i j‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hFirst : Real.exp (-c₁ * S) ≤ Real.exp (-min c₁ c₂ * S) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hS
    linarith
  have hSecond : Real.exp (-c₂ * S) ≤ Real.exp (-min c₁ c₂ * S) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hS
    linarith
  change 2 * Real.exp (-c₁ * S) + Real.exp (-c₂ * S) ≤ 3 * Real.exp (-min c₁ c₂ * S)
  linarith

end PeriodicBands
