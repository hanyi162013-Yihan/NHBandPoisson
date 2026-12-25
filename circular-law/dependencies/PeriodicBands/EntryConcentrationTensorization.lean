module

public import PeriodicBands.FiniteFamilyFixedRadius
public import PeriodicBands.ProductEventSections

/-! # Tensorizing the uniform original-entry concentration gap

The joint bound is on the actual product law. Centers and weights may be
chosen from independent outside data before the tested labels are read.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem finite_product_coordinate_event_real {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : (i : ι) → Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (s : (i : ι) → Set (Ω i)) :
    (Measure.pi μ).real {x | ∀ i, x i ∈ s i} = ∏ i, (μ i).real (s i) := by
  have hSet : {x | ∀ i, x i ∈ s i} = Set.univ.pi s := by ext x; simp
  rw [hSet]
  simp only [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]

def FixedEntryConcentration {F : Type*} (laws : F → RealEntryLaw) (ell δ p : ℝ) : Prop :=
  ∀ f : F, ∀ θ : ℝ, ell ≤ θ → ∀ u : ℂ,
    (laws f).law.real {x : ℝ | ‖((θ * x : ℝ) : ℂ) - u‖ < δ} ≤ p

theorem FixedEntryConcentration.tensorize {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) {ι : Type*} [Fintype ι]
    (tags : ι → F) (θ : ι → ℝ) (hθ : ∀ i, ell ≤ θ i) (u : ι → ℂ) :
    (Measure.pi (fun i => (laws (tags i)).law)).real
      {x : ι → ℝ | ∀ i, ‖((θ i * x i : ℝ) : ℂ) - u i‖ < δ} ≤ p ^ Fintype.card ι := by
  change (Measure.pi (fun i => (laws (tags i)).law)).real
    {x : ι → ℝ | ∀ i, x i ∈ {y : ℝ | ‖((θ i * y : ℝ) : ℂ) - u i‖ < δ}} ≤ _
  rw [finite_product_coordinate_event_real]
  calc
    _ ≤ ∏ _ : ι, p := Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun i _ => hSmall (tags i) (θ i) (hθ i) (u i))
    _ = _ := by simp

theorem FixedEntryConcentration.independent_outside_data {F : Type*} {laws : F → RealEntryLaw}
    {ell δ p : ℝ} (hSmall : FixedEntryConcentration laws ell δ p)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] (tags : ι → F) (θ : Ω → ι → ℝ) (u : Ω → ι → ℂ)
    (hθMeas : ∀ i, Measurable (fun ω => θ ω i)) (huMeas : ∀ i, Measurable (fun ω => u ω i))
    (hθ : ∀ᵐ ω ∂μ, ∀ i, ell ≤ θ ω i) :
    (μ.prod (Measure.pi (fun i => (laws (tags i)).law))).real
      {z : Ω × (ι → ℝ) | ∀ i, ‖((θ z.1 i * z.2 i : ℝ) : ℂ) - u z.1 i‖ < δ} ≤ p ^ Fintype.card ι := by
  let ν := Measure.pi (fun i => (laws (tags i)).law)
  let E : Set (Ω × (ι → ℝ)) := {z | ∀ i, ‖((θ z.1 i * z.2 i : ℝ) : ℂ) - u z.1 i‖ < δ}
  have hE : MeasurableSet E := by
    dsimp only [E]
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_lt _ measurable_const
    exact ((Complex.measurable_ofReal.comp (((hθMeas i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd))).sub ((huMeas i).comp measurable_fst)).norm
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint : ∀ᵐ ω ∂μ, ν.real {x | (ω, x) ∈ E} ≤ p ^ Fintype.card ι := by
    filter_upwards [hθ] with ω hω
    exact hSmall.tensorize tags (θ ω) hω (u ω)
  have h := integral_mono_ae (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa using h

theorem finite_family_fixed_entry_concentration {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell : ℝ} (hell : 0 < ell) :
    ∃ δ p : ℝ, 0 < δ ∧ 0 < p ∧ p < 1 ∧ FixedEntryConcentration laws ell δ p :=
  finite_family_weighted_fixed_radius_concentration laws hell

end PeriodicBands
