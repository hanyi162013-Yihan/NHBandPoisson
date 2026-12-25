module

public import PeriodicBands.FixedRadiusEntryConcentration

/-! # Uniform entry concentration constants at the start of Lemma C.7 -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem finite_family_weighted_fixed_radius_concentration {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell : ℝ} (hell : 0 < ell) :
    ∃ δ0 p0 : ℝ, 0 < δ0 ∧ 0 < p0 ∧ p0 < 1 ∧
      ∀ f : F, ∀ θ : ℝ, ell ≤ θ → ∀ u : ℂ,
      (laws f).law.real {x : ℝ | ‖((θ * x : ℝ) : ℂ) - u‖ < δ0} ≤ p0 := by
  obtain ⟨p, δ, hp, hδ, boxes, ρ, hFamily⟩ := finite_family_common_selectors laws
  letI : ∀ f, IsProbabilityMeasure (ρ f) := fun f => (hFamily f).1
  refine ⟨ell * δ / 4, 1 - (p : ℝ) / 2, by positivity,
    by have := p.2.2; linarith, by linarith, ?_⟩
  intro f θ hθ u
  let box := boxes f
  letI := box.positive_probability
  letI := box.negative_probability
  have hPos : ∀ᵐ x ∂(laws f).law[|Icc box.ap box.bp], box.ap ≤ x := by
    have hs : ∀ᵐ x ∂(laws f).law[|Icc box.ap box.bp], x ∈ Icc box.ap box.bp := by
      rw [ae_iff]
      exact conditional_component_supported (laws f).law measurableSet_Icc
    filter_upwards [hs] with x hx
    exact hx.1
  have hNeg : ∀ᵐ x ∂(laws f).law[|Icc box.an box.bn], x ≤ box.bn := by
    have hs : ∀ᵐ x ∂(laws f).law[|Icc box.an box.bn], x ∈ Icc box.an box.bn := by
      rw [ae_iff]
      exact conditional_component_supported (laws f).law measurableSet_Icc
    filter_upwards [hs] with x hx
    exact hx.2
  have hGap : box.bn < box.ap := by linarith [box.positive, box.negative]
  have hWide := fair_component_fixed_disk_bound _ _ hGap hell hθ hPos hNeg u
  have hRadius : ell * δ / 4 ≤ ell * (box.ap - box.bn) / 4 := by
    have h := mul_le_mul_of_nonneg_left (hFamily f).2.2 hell.le
    linarith
  have hSub : {x : ℝ | ‖((θ * x : ℝ) : ℂ) - u‖ < ell * δ / 4} ⊆
      {x : ℝ | ‖((θ * x : ℝ) : ℂ) - u‖ < ell * (box.ap - box.bn) / 4} :=
    fun _ hx => lt_of_lt_of_le hx hRadius
  have hSelected : box.selectedLaw.real {x : ℝ | ‖((θ * x : ℝ) : ℂ) - u‖ < ell * δ / 4} ≤ 1 / 2 :=
    (measureReal_mono (h₂ := measure_ne_top box.selectedLaw _) hSub).trans hWide
  have hDirect := original_direct_selected_sampling (laws f) box p (ρ f) (hFamily f).2.1
  have h := direct_selected_probability_bound (laws f).law box.selectedLaw (ρ f) p hDirect _ hSelected
  linarith

end PeriodicBands
