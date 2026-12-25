module

public import PeriodicBands.ComplexEntryProjectionConcentration
public import PeriodicBands.ComplexPairPatternSampling
public import PeriodicBands.NonidenticalSelectorRetention
public import PeriodicBands.ComplexFiniteFamilyPairSeparation

/-! # Complex projection concentration for every prescribed finite law pattern -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory EllipticLaw.Section4 Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem complex_projection_concentration_from_pair_pattern {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (μ : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (μ i)]
    {δ M p₀ : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hp₀ : 0 < p₀)
    (hp : ∀ j, p₀ ≤ ((μ j).prod (μ j)).real {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ M})
    (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (b : κ → ℂ) :
    (Measure.pi μ).real
      {z | (∑ i, ‖(T *ᵥ z) i + b i‖ ^ 2) ≤ (δ ^ 2 * p₀ / 32) * ∑ i, ∑ j, ‖T i j‖ ^ 2} ≤
      2 * Real.exp (-(realProjectionFailureRate 1 1 * (δ / (2 * M)) ^ 2 * p₀ / 2) * ∑ i, ∑ j, ‖T i j‖ ^ 2) +
        Real.exp (-(p₀ ^ 2 / 2) * ∑ i, ∑ j, ‖T i j‖ ^ 2) := by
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
  let p := fun j => eventSelectorParameter ((μ j).prod (μ j)) D
  let S := ∑ i, ∑ j, ‖T i j‖ ^ 2
  let μA := Measure.pi (fun j => (μ j).prod (μ j))
  let μF := EllipticLaw.subsetSamplingMeasure (ι := ι) fairChoiceParameter
  have hMP := selective_complex_pair_pattern_measurePreserving μ D hD hSymm
  let E₀ : Set (ι → ℂ) := {z | (∑ i, ‖(T *ᵥ z) i + b i‖ ^ 2) ≤ (δ ^ 2 * p₀ / 32) * S}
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
  let Bad₀ : Set (ι → Bool) := {σ | (∑ i, ∑ j, ‖complexSelectedColumns T σ i j‖ ^ 2) ≤ p₀ * S / 2}
  have hBad₀ : MeasurableSet Bad₀ := (Set.toFinite _).measurableSet
  let Bad := σ ⁻¹' Bad₀
  have hSel := event_selector_pattern_measurePreserving (fun j => (μ j).prod (μ j)) D hD
  have hBad : MeasurableSet Bad := hSel.measurable hBad₀
  let c := realProjectionFailureRate 1 1 * (δ / (2 * M)) ^ 2
  have hc : 0 < c := mul_pos (realProjectionFailureRate_pos 1 (by norm_num)) (sq_pos_of_pos (by positivity))
  let C := 2 * Real.exp (-(c * p₀ / 2) * S)
  have hGood : ∀ᵐ x ∂μA, x ∉ Bad → q x ≤ C := by
    apply ae_of_all
    intro x hx
    let S' := ∑ i, ∑ j, ‖complexSelectedColumns T (σ x) i j‖ ^ 2
    have hRet : p₀ * S / 2 ≤ S' := le_of_not_ge hx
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
  change μA.real Bad = (Measure.pi (fun j => bernoulliMeasure true false (p j))).real Bad₀ at hBadEq
  have hBadBound : μA.real Bad ≤ Real.exp (-(p₀ ^ 2 / 2) * S) := by
    rw [hBadEq]
    exact nonidentical_selector_complex_column_retention T hT p hp₀.le hp
  have hOrig := congrArg ENNReal.toReal (hMP.measure_preimage hE₀.nullMeasurableSet)
  change (μA.prod μF).real E = (Measure.pi μ).real E₀ at hOrig
  change (Measure.pi μ).real E₀ ≤ C + Real.exp (-(p₀ ^ 2 / 2) * S)
  rw [← hOrig, product_event_real_eq_integral_sections μA μF hE]
  change (∫ x, q x ∂μA) ≤ _
  exact hAverage.trans (add_le_add le_rfl hBadBound)

theorem finite_family_centered_complex_projection_contraction
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      ∀ m n : ℕ, ∀ tags : Fin n → F, ∀ T : Matrix (Fin m) (Fin n) ℂ, ‖T‖ ≤ 1 → ∀ b : Fin m → ℂ,
        (Measure.pi (fun j => (laws (tags j)).law)).real
          {z | (∑ i, ‖(T *ᵥ z) i + b i‖ ^ 2) ≤ a * ∑ i, ∑ j, ‖T i j‖ ^ 2} ≤
          3 * Real.exp (-c * ∑ i, ∑ j, ‖T i j‖ ^ 2) := by
  obtain ⟨δ, M, p, hδ, hM, hp, hSep⟩ := finite_family_centered_complex_bounded_pair_separation laws
  let c₁ := realProjectionFailureRate 1 1 * (δ / (2 * M)) ^ 2 * p / 2
  let c₂ := p ^ 2 / 2
  have hc₁ : 0 < c₁ := by
    have hRate := realProjectionFailureRate_pos 1 (by norm_num : (0 : ℝ) < 1)
    dsimp only [c₁]
    positivity
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  refine ⟨δ ^ 2 * p / 32, min c₁ c₂, by positivity, lt_min hc₁ hc₂, ?_⟩
  intro m n tags T hT b
  have hRaw := complex_projection_concentration_from_pair_pattern (fun j => (laws (tags j)).law)
    hδ hM hp (fun j => hSep (tags j)) T hT b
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
