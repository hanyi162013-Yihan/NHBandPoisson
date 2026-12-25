module

public import PeriodicBands.FiniteFamilyComplexSmallBall

/-! # Scalar small balls after revealing independent outside data

Coefficients, positive weights and the complex shift may depend measurably
on arbitrary outside data. The tested labels retain their prescribed
independent original laws. Integrating the pointwise section bound gives
the same C/sqrt(k) failure probability on the full product sample space.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def WeightedComplexPatternConcentration {F : Type*} (laws : F → RealEntryLaw) (ell c C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ tags : Fin n → F, ∀ a : Fin n → ℂ, ∀ θ : Fin n → ℝ,
    ∀ s : Finset (Fin n), s.Nonempty → ∀ β : ℝ, ∀ u : ℂ,
    0 < β → (∀ i ∈ s, β ≤ ‖a i‖) → (∀ i ∈ s, ell ≤ θ i) →
    (Measure.pi (fun i : Fin n => (laws (tags i)).law)).real
      {x | ‖complexLinearForm (fun i => a i * (θ i : ℂ)) x - u‖ < c * β} ≤ C / Real.sqrt s.card

theorem finite_family_exists_weighted_concentration {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell : ℝ} (hell : 0 < ell) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ WeightedComplexPatternConcentration laws ell c C :=
  finite_family_weighted_complex_smallBall laws hell

theorem WeightedComplexPatternConcentration.independent_outside_data
    {F : Type*} {laws : F → RealEntryLaw} {ell c C : ℝ}
    (hSmall : WeightedComplexPatternConcentration laws ell c C)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (tags : Fin n → F) (s : Finset (Fin n)) (hs : s.Nonempty)
    (a : Ω → Fin n → ℂ) (θ : Ω → Fin n → ℝ) (u : Ω → ℂ)
    (haMeas : ∀ i, Measurable (fun ω => a ω i)) (hθMeas : ∀ i, Measurable (fun ω => θ ω i))
    (huMeas : Measurable u) {β : ℝ} (hβ : 0 < β)
    (ha : ∀ᵐ ω ∂μ, ∀ i ∈ s, β ≤ ‖a ω i‖) (hθ : ∀ᵐ ω ∂μ, ∀ i ∈ s, ell ≤ θ ω i) :
    (μ.prod (Measure.pi (fun i : Fin n => (laws (tags i)).law))).real
      {z | ‖complexLinearForm (fun i => a z.1 i * (θ z.1 i : ℂ)) z.2 - u z.1‖ < c * β} ≤
        C / Real.sqrt s.card := by
  let ν := Measure.pi (fun i : Fin n => (laws (tags i)).law)
  let E : Set (Ω × (Fin n → ℝ)) :=
    {z | ‖complexLinearForm (fun i => a z.1 i * (θ z.1 i : ℂ)) z.2 - u z.1‖ < c * β}
  have hSum : Measurable (fun z : Ω × (Fin n → ℝ) =>
      complexLinearForm (fun i => a z.1 i * (θ z.1 i : ℂ)) z.2) := by
    unfold complexLinearForm
    apply Finset.measurable_sum
    intro i _
    exact ((haMeas i).comp measurable_fst |>.mul
      (Complex.measurable_ofReal.comp ((hθMeas i).comp measurable_fst))).mul
        (Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd))
  have hE : MeasurableSet E := measurableSet_lt (hSum.sub (huMeas.comp measurable_fst)).norm measurable_const
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint : ∀ᵐ ω ∂μ, ν.real {x | (ω, x) ∈ E} ≤ C / Real.sqrt s.card := by
    filter_upwards [ha, hθ] with ω hωa hωθ
    exact hSmall n tags (a ω) (θ ω) s hs β (u ω) hβ hωa hωθ
  have h := integral_mono_ae (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa using h

end PeriodicBands
