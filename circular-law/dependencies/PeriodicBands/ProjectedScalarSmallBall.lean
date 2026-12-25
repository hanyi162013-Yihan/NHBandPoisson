module

public import PeriodicBands.ProjectionNormalGeometry
public import PeriodicBands.PhysicalOriginalRow
public import PeriodicBands.ConditionalScalarSmallBall

/-! # Original-law scalar small balls for a projected row with a large normal

The chosen normal is used only in a fixed scalar section. The event whose
probability is bounded is the actual norm of the orthogonal projection.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix ContinuousLinearMap
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def normalScalarCoefficients {w : ℕ} (s : ℝ) (v : EuclideanSpace ℂ (Fin w)) : Fin w → ℂ :=
  fun j => star (v j) / (Real.sqrt s : ℂ)

def normalScalarShift {w : ℕ} (v : EuclideanSpace ℂ (Fin w)) (D : Fin w → ℂ) : ℂ :=
  -(∑ j, star (v j) * D j)

theorem normalScalarCoefficients_norm {w : ℕ} (s : ℝ) (v : EuclideanSpace ℂ (Fin w)) (j : Fin w) :
    ‖normalScalarCoefficients s v j‖ = ‖v j‖ / Real.sqrt s := by
  rw [normalScalarCoefficients, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg s)]

theorem inner_physical_row_eq_scalar_form {w : ℕ} {s : ℝ} (hs : 0 < s)
    (v : EuclideanSpace ℂ (Fin w)) (θ : Fin w → ℝ) (D : Fin w → ℂ) (x : Fin w → ℝ) :
    ⟪v, physicalOriginalRow s θ D x⟫ =
      complexLinearForm (fun j => normalScalarCoefficients s v j * (θ j : ℂ)) x - normalScalarShift v D := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, physicalOriginalRow_apply hs, complexLinearForm,
    normalScalarShift, sub_neg_eq_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold normalScalarCoefficients
  have hRoot : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
  push_cast
  field_simp [hRoot]
  <;> ring

theorem WeightedComplexPatternConcentration.projected_row_with_large_normal
    {F : Type*} {laws : F → RealEntryLaw} {ell c C : ℝ}
    (hSmall : WeightedComplexPatternConcentration laws ell c C)
    {w : ℕ} {s : ℝ} (hs : 0 < s) (tags : Fin w → F) (θ : Fin w → ℝ) (D : Fin w → ℂ)
    (R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (hR : IsStarProjection R)
    (v : EuclideanSpace ℂ (Fin w)) (hv : ‖v‖ = 1) (hRv : R v = v)
    (S : Finset (Fin w)) (hS : S.Nonempty) {β : ℝ} (hβ : 0 < β)
    (hLarge : ∀ j ∈ S, β ≤ ‖v j‖) (hθ : ∀ j ∈ S, ell ≤ θ j) :
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x | ‖R (physicalOriginalRow s θ D x)‖ < c * β / Real.sqrt s} ≤ C / Real.sqrt S.card := by
  have hRoot : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hCoefficients : ∀ j ∈ S, β / Real.sqrt s ≤ ‖normalScalarCoefficients s v j‖ := by
    intro j hj
    rw [normalScalarCoefficients_norm]
    exact div_le_div_of_nonneg_right (hLarge j hj) hRoot.le
  have hScalar := hSmall w tags (normalScalarCoefficients s v) θ S hS (β / Real.sqrt s)
    (normalScalarShift v D) (div_pos hβ hRoot) hCoefficients hθ
  apply (measureReal_mono (h₂ := measure_ne_top _ _) ?_).trans hScalar
  intro x hx
  have hInner := fixed_unit_normal_inner_norm_le_projection R hR v hv hRv (physicalOriginalRow s θ D x)
  rw [inner_physical_row_eq_scalar_form hs] at hInner
  apply hInner.trans_lt
  simpa only [Set.mem_ofPred_eq, mul_div_assoc] using hx

end PeriodicBands
