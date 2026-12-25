module

public import PeriodicBands.OriginalOrthogonalRowBound

/-! # Actual original rows at the physical square-root variance scale -/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def physicalOriginalRow {w : ℕ} (s : ℝ) (θ : Fin w → ℝ) (D : Fin w → ℂ) (x : Fin w → ℝ) :
    EuclideanSpace ℂ (Fin w) :=
  (((Real.sqrt s)⁻¹ : ℝ) : ℂ) • originalAffineRow θ (fun j => (Real.sqrt s : ℂ) * D j) x

theorem physicalOriginalRow_apply {w : ℕ} {s : ℝ} (hs : 0 < s)
    (θ : Fin w → ℝ) (D : Fin w → ℂ) (x : Fin w → ℝ) (i : Fin w) :
    physicalOriginalRow s θ D x i = ((θ i * x i / Real.sqrt s : ℝ) : ℂ) + D i := by
  have hRoot : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
  change (((Real.sqrt s)⁻¹ : ℝ) : ℂ) * (((θ i * x i : ℝ) : ℂ) + (Real.sqrt s : ℂ) * D i) = _
  push_cast
  field_simp [hRoot]
  <;> ring

theorem physicalOriginalRow_continuous {w : ℕ} (s : ℝ) (θ : Fin w → ℝ) (D : Fin w → ℂ) :
    Continuous (physicalOriginalRow s θ D) := by
  unfold physicalOriginalRow
  have hScalar : Continuous (fun _ : Fin w → ℝ => (((Real.sqrt s)⁻¹ : ℝ) : ℂ)) := continuous_const
  exact hScalar.smul (originalAffineRow_continuous θ (fun j => (Real.sqrt s : ℂ) * D j))

theorem physicalOriginalRow_projection_norm {w : ℕ} (s : ℝ) (θ : Fin w → ℝ) (D : Fin w → ℂ)
    (R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (x : Fin w → ℝ) :
    ‖R (physicalOriginalRow s θ D x)‖ =
      ‖R (originalAffineRow θ (fun j => (Real.sqrt s : ℂ) * D j) x)‖ / Real.sqrt s := by
  rw [physicalOriginalRow, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s)), div_eq_mul_inv, mul_comm]

theorem OriginalOrthogonalRowBound.physical {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a) {s : ℝ} (hs : 0 < s)
    (w : ℕ) (tags : Fin w → F) (θ : Fin w → ℝ) (hθ : ∀ j, θ j ∈ Set.Icc ell L)
    (D : Fin w → ℂ) (R : EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w))
    (hR : IsStarProjection R) (r : ℕ) (hr : r ≤ Module.finrank ℂ R.range) :
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x | ‖R (physicalOriginalRow s θ D x)‖ < a * Real.sqrt ((r : ℝ) / s)} ≤ 3 * Real.exp (-a * r) := by
  have hEvent : {x : Fin w → ℝ | ‖R (physicalOriginalRow s θ D x)‖ < a * Real.sqrt ((r : ℝ) / s)} =
      {x | ‖R (originalAffineRow θ (fun j => (Real.sqrt s : ℂ) * D j) x)‖ < a * Real.sqrt (r : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, physicalOriginalRow_projection_norm, Real.sqrt_div (Nat.cast_nonneg r),
      ← mul_div_assoc]
    exact div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hs)
  rw [hEvent]
  exact hSmall w tags θ hθ _ R hR r hr

end PeriodicBands
