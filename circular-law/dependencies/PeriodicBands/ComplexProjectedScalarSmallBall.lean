module

public import PeriodicBands.ComplexPhysicalRow
public import PeriodicBands.LargeCoordinateNormal

/-! # The actual complex fresh-row scalar test after fixing a large-coordinate normal -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix EllipticLaw.Section4 ContinuousLinearMap
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def ComplexWeightedScalarConcentration {F : Type*} (laws : F → CenteredUnitLaw) (ell c C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ tags : Fin n → F, ∀ a θ : Fin n → ℂ,
    ∀ s : Finset (Fin n), s.Nonempty → ∀ β : ℝ, ∀ u : ℂ,
    0 < β → (∀ i ∈ s, β ≤ ‖a i‖) → (∀ i ∈ s, ell ≤ ‖θ i‖) →
    (Measure.pi (fun i : Fin n => (laws (tags i)).law)).real
      {x | ‖complexEntryLinearForm (fun i => a i * θ i) x - u‖ < c * β} ≤ C / Real.sqrt s.card

theorem finite_family_complex_weighted_scalar_concentration {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → CenteredUnitLaw) {ell : ℝ} (hell : 0 < ell) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ComplexWeightedScalarConcentration laws ell c C :=
  finite_family_centered_complex_scalar_weights laws hell

theorem inner_complex_physical_row_eq_scalar_form {w : ℕ} {s : ℝ} (hs : 0 < s)
    (v : EuclideanSpace ℂ (Fin w)) (θ : Fin w → ℂ) (D : Fin w → ℂ) (x : Fin w → ℂ) :
    ⟪v, complexPhysicalRow s θ D x⟫ =
      complexEntryLinearForm (fun j => normalScalarCoefficients s v j * θ j) x - normalScalarShift v D := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, complex_physical_row_apply hs, complexEntryLinearForm,
    normalScalarShift, sub_neg_eq_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold normalScalarCoefficients
  have hRoot : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
  push_cast
  field_simp [hRoot]
  <;> ring

theorem ComplexWeightedScalarConcentration.projected_row_with_large_normal
    {F : Type*} {laws : F → CenteredUnitLaw} {ell c C : ℝ}
    (hSmall : ComplexWeightedScalarConcentration laws ell c C)
    {w : ℕ} {s : ℝ} (hs : 0 < s) (tags : Fin w → F) (θ : Fin w → ℂ) (D : Fin w → ℂ)
    (R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (hR : IsStarProjection R)
    (v : EuclideanSpace ℂ (Fin w)) (hv : ‖v‖ = 1) (hRv : R v = v)
    (S : Finset (Fin w)) (hS : S.Nonempty) {β : ℝ} (hβ : 0 < β)
    (hLarge : ∀ j ∈ S, β ≤ ‖v j‖) (hθ : ∀ j ∈ S, ell ≤ ‖θ j‖) :
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x | ‖R (complexPhysicalRow s θ D x)‖ < c * β / Real.sqrt s} ≤ C / Real.sqrt S.card := by
  have hRoot : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hCoefficients : ∀ j ∈ S, β / Real.sqrt s ≤ ‖normalScalarCoefficients s v j‖ := by
    intro j hj
    rw [normalScalarCoefficients_norm]
    exact div_le_div_of_nonneg_right (hLarge j hj) hRoot.le
  have hScalar := hSmall w tags (normalScalarCoefficients s v) θ S hS (β / Real.sqrt s)
    (normalScalarShift v D) (div_pos hβ hRoot) hCoefficients hθ
  apply (measureReal_mono (h₂ := measure_ne_top _ _) ?_).trans hScalar
  intro x hx
  have hInner := fixed_unit_normal_inner_norm_le_projection R hR v hv hRv (complexPhysicalRow s θ D x)
  rw [inner_complex_physical_row_eq_scalar_form hs] at hInner
  apply hInner.trans_lt
  simpa only [Set.mem_ofPred_eq, mul_div_assoc] using hx

theorem ComplexWeightedScalarConcentration.projected_row_with_large_normal_count
    {F : Type*} {laws : F → CenteredUnitLaw} {ell c C : ℝ}
    (hSmall : ComplexWeightedScalarConcentration laws ell c C) (hC : 0 ≤ C)
    {w k : ℕ} (hk : 0 < k) {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    (tags : Fin w → F) (θ : Fin w → ℂ) (hθ : ∀ j, ell ≤ ‖θ j‖) (D : Fin w → ℂ)
    (R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (hR : IsStarProjection R)
    (hNormal : LargeCoordinateNormal R β k) :
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x | ‖R (complexPhysicalRow s θ D x)‖ < c * β / Real.sqrt s} ≤ C / Real.sqrt k := by
  obtain ⟨v, hv, hRv, hCount⟩ := hNormal
  let S := (Finset.univ : Finset (Fin w)).filter (fun i => β ≤ ‖v i‖)
  have hS : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk hCount)
  have hLarge : ∀ j ∈ S, β ≤ ‖v j‖ := fun _ hj => (Finset.mem_filter.mp hj).2
  have h := hSmall.projected_row_with_large_normal hs tags θ D R hR v hv hRv S hS hβ hLarge (fun j _ => hθ j)
  apply h.trans
  have hRoot : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hCard : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hCount
  exact div_le_div_of_nonneg_left hC hRoot (Real.sqrt_le_sqrt hCard)

end PeriodicBands
