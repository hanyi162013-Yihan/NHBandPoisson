module

public import PeriodicBands.OriginalScalarMiddleReadout

/-! # Actual original endpoint pivots and triangular-panel invertibility -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

theorem original_array_entries_nonzero_ae {n m : ℕ} (laws : Fin n → Fin m → RealEntryLaw)
    (hNoAtom : ∀ i j, (laws i j).law {0} = 0) :
    ∀ᵐ x ∂(Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))), ∀ i j, x i j ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  have hLaw : ∀ᵐ t ∂(laws i j).law, t ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_eq_eq_singleton] using hNoAtom i j
  have hEval := (measurePreserving_eval (fun j => (laws i j).law) j).comp
    (measurePreserving_eval (fun i => Measure.pi (fun j => (laws i j).law)) i)
  exact hEval.quasiMeasurePreserving.ae hLaw

theorem original_noise_entries_nonzero_ae {n m : ℕ} (hm : 0 < m)
    (laws : Fin n → Fin m → RealEntryLaw) (θ : Fin n → Fin m → ℝ)
    (hθ : ∀ i j, θ i j ≠ 0) (hNoAtom : ∀ i j, (laws i j).law {0} = 0) :
    ∀ᵐ x ∂(Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))),
      ∀ i j, originalRectangularNoise θ x i j ≠ 0 := by
  have hRoot : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  filter_upwards [original_array_entries_nonzero_ae laws hNoAtom] with x hx
  intro i j
  change ((θ i j * x i j / Real.sqrt m : ℝ) : ℂ) ≠ 0
  exact_mod_cast div_ne_zero (mul_ne_zero (hθ i j) (hx i j)) hRoot

theorem original_noise_entry_nonzero_ae {n m : ℕ} (hm : 0 < m)
    (laws : Fin n → Fin m → RealEntryLaw) (θ : Fin n → Fin m → ℝ)
    (i : Fin n) (j : Fin m) (hθ : θ i j ≠ 0) (hNoAtom : (laws i j).law {0} = 0) :
    ∀ᵐ x ∂(Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))),
      originalRectangularNoise θ x i j ≠ 0 := by
  have hLaw : ∀ᵐ t ∂(laws i j).law, t ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_eq_eq_singleton] using hNoAtom
  have hEval := (measurePreserving_eval (fun j => (laws i j).law) j).comp
    (measurePreserving_eval (fun i => Measure.pi (fun j => (laws i j).law)) i)
  have hRoot : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  filter_upwards [hEval.quasiMeasurePreserving.ae hLaw] with x hx
  change ((θ i j * x i j / Real.sqrt m : ℝ) : ℂ) ≠ 0
  exact_mod_cast div_ne_zero (mul_ne_zero hθ hx) hRoot

theorem original_scalar_middle_panels_isUnit_ae {w : ℕ}
    (laws : Fin w → Fin (2 * w + 1) → RealEntryLaw) (θ : Fin w → Fin (2 * w + 1) → ℝ)
    (hθ : ∀ i j, θ i j ≠ 0)
    (hNoAtom : ∀ i, (laws i ⟨0, by omega⟩).law {0} = 0 ∧ (laws i ⟨2 * w, by omega⟩).law {0} = 0) :
    ∀ᵐ x ∂(Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))),
      IsUnit (scalarMiddleLeftPanel (originalRectangularNoise θ x)) ∧
        IsUnit (scalarMiddleRightPanel (originalRectangularNoise θ x)) := by
  have hLeft : ∀ᵐ x ∂(Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))),
      ∀ i, originalRectangularNoise θ x i ⟨0, by omega⟩ ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    exact original_noise_entry_nonzero_ae (by omega) laws θ i _ (hθ i _) (hNoAtom i).1
  have hRight : ∀ᵐ x ∂(Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))),
      ∀ i, originalRectangularNoise θ x i ⟨2 * w, by omega⟩ ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    exact original_noise_entry_nonzero_ae (by omega) laws θ i _ (hθ i _) (hNoAtom i).2
  filter_upwards [hLeft, hRight] with x hx hy
  exact scalar_middle_panels_isUnit _ hx hy

end PeriodicBands
