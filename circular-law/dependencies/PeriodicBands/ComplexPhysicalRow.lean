module

public import PeriodicBands.ComplexEntrySmallBallWeights

/-! # Genuinely complex original rows at their physical variance scale -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4 ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def ComplexWeightedOrthogonalRowBound {F : Type*} (laws : F → CenteredUnitLaw) (ell L a : ℝ) : Prop :=
  ∀ w : ℕ, ∀ tags : Fin w → F, ∀ θ : Fin w → ℂ, (∀ j, ‖θ j‖ ∈ Set.Icc ell L) →
    ∀ b : Fin w → ℂ, ∀ R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w), IsStarProjection R →
    ∀ r : ℕ, r ≤ Module.finrank ℂ R.range →
      (Measure.pi (fun j => (laws (tags j)).law)).real
        {x | ‖R (WithLp.toLp 2 (fun j => θ j * x j + b j))‖ < a * Real.sqrt (r : ℝ)} ≤ 3 * Real.exp (-a * r)

theorem finite_family_complex_weighted_orthogonal_row_bound
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ ComplexWeightedOrthogonalRowBound laws ell L a :=
  finite_family_centered_complex_weighted_row_projection laws hell hL

def complexPhysicalRow {w : ℕ} (s : ℝ) (θ D x : Fin w → ℂ) : EuclideanSpace ℂ (Fin w) :=
  (((Real.sqrt s)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (fun j => θ j * x j + (Real.sqrt s : ℂ) * D j)

def complexPhysicalMatrix {m n : ℕ} (s : ℝ) (θ D x : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i => complexPhysicalRow s (θ i) (D i) (x i)

theorem complex_physical_row_apply {w : ℕ} {s : ℝ} (hs : 0 < s)
    (θ D x : Fin w → ℂ) (i : Fin w) : complexPhysicalRow s θ D x i = θ i * x i / (Real.sqrt s : ℂ) + D i := by
  have hRoot : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
  change (((Real.sqrt s)⁻¹ : ℝ) : ℂ) * (θ i * x i + (Real.sqrt s : ℂ) * D i) = _
  push_cast
  field_simp [hRoot]

theorem complex_physical_row_continuous {w : ℕ} (s : ℝ) (θ D : Fin w → ℂ) :
    Continuous (complexPhysicalRow s θ D) := by
  unfold complexPhysicalRow
  have hRow : Continuous (fun x : Fin w → ℂ => WithLp.toLp 2 (fun j => θ j * x j + (Real.sqrt s : ℂ) * D j)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin w => ℂ)).comp
    fun_prop
  exact hRow.const_smul ((((Real.sqrt s)⁻¹ : ℝ) : ℂ))

theorem complex_physical_row_projection_norm {w : ℕ} (s : ℝ) (θ D : Fin w → ℂ)
    (R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (x : Fin w → ℂ) :
    ‖R (complexPhysicalRow s θ D x)‖ =
      ‖R (WithLp.toLp 2 (fun j => θ j * x j + (Real.sqrt s : ℂ) * D j))‖ / Real.sqrt s := by
  rw [complexPhysicalRow, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s)), div_eq_mul_inv, mul_comm]

theorem ComplexWeightedOrthogonalRowBound.physical {F : Type*} {laws : F → CenteredUnitLaw}
    {ell L a : ℝ} (hSmall : ComplexWeightedOrthogonalRowBound laws ell L a)
    {s : ℝ} (hs : 0 < s) (w : ℕ) (tags : Fin w → F) (θ : Fin w → ℂ)
    (hθ : ∀ j, ‖θ j‖ ∈ Set.Icc ell L) (D : Fin w → ℂ)
    (R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w))
    (hR : IsStarProjection R) (r : ℕ) (hr : r ≤ Module.finrank ℂ R.range) :
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x | ‖R (complexPhysicalRow s θ D x)‖ < a * Real.sqrt ((r : ℝ) / s)} ≤ 3 * Real.exp (-a * r) := by
  have hEvent : {x : Fin w → ℂ | ‖R (complexPhysicalRow s θ D x)‖ < a * Real.sqrt ((r : ℝ) / s)} =
      {x | ‖R (WithLp.toLp 2 (fun j => θ j * x j + (Real.sqrt s : ℂ) * D j))‖ < a * Real.sqrt (r : ℝ)} := by
    ext x
    simp only [Set.mem_setOf_eq, complex_physical_row_projection_norm, Real.sqrt_div (Nat.cast_nonneg r), ← mul_div_assoc]
    exact div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hs)
  rw [hEvent]
  exact hSmall w tags θ hθ _ R hR r hr

end PeriodicBands
