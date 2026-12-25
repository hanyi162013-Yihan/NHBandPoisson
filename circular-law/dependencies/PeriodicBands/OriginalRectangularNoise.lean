module

public import PeriodicBands.RectangularOriginalVolume
public import PeriodicBands.OriginalRowArrayLaw

/-! # The finite-second-moment noise cutoff for an actual rectangular row array -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def originalRectangularNoise {m w : ℕ} (θ : Fin m → Fin w → ℝ) (x : Fin m → Fin w → ℝ) :
    Matrix (Fin m) (Fin w) ℂ := fun i j => ((θ i j * x i j / Real.sqrt w : ℝ) : ℂ)

theorem physicalOriginalMatrix_eq_noise_add {m w : ℕ} (hw : 0 < w)
    (θ : Fin m → Fin w → ℝ) (D : Matrix (Fin m) (Fin w) ℂ) (x : Fin m → Fin w → ℝ) :
    physicalOriginalMatrix (w : ℝ) θ D x = originalRectangularNoise θ x + D := by
  ext i j
  exact physicalOriginalRow_apply (by exact_mod_cast hw) _ _ _ _

theorem rectangular_noise_normalized_energy {m w : ℕ} (θ x : Fin m → Fin w → ℝ) :
    (∑ i, ∑ j, ‖originalRectangularNoise θ x i j‖ ^ 2) / w =
      rawEnergyAverage w (Function.uncurry θ) (Function.uncurry x) := by
  simp only [originalRectangularNoise, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg w : (0 : ℝ) ≤ w), rawEnergyAverage, Fintype.sum_prod_type,
    Function.uncurry_apply_pair, ← Finset.sum_div]
  ring

theorem original_rectangular_noise_energy_cutoff {F : Type*} [Fintype F]
    (laws : F → RealEntryLaw) {m w : ℕ} (hw : 0 < w) (hm : m ≤ w)
    (tags : Fin m → Fin w → F) (θ : Fin m → Fin w → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hθ : ∀ i j, θ i j ^ 2 ≤ B) :
    (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))).real
      {x | (B + 2) * w < ∑ i, ∑ j, ‖originalRectangularNoise θ x i j‖ ^ 2} ≤
      noiseEnergyFailureBudget laws B w := by
  let tags' := Function.uncurry tags
  let θ' := Function.uncurry θ
  let E : Set ((Fin m × Fin w) → ℝ) := {ξ | B + 2 < rawEnergyAverage w θ' ξ}
  have hE : MeasurableSet E := by
    have hContinuous : Continuous (rawEnergyAverage w θ') := by unfold rawEnergyAverage; fun_prop
    exact measurableSet_lt measurable_const hContinuous.measurable
  have hMP := independent_rows_uncurry_measurePreserving (fun p : Fin m × Fin w => (laws (tags' p)).law)
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  have hSet : {x : Fin m → Fin w → ℝ | (B + 2) * w < ∑ i, ∑ j, ‖originalRectangularNoise θ x i j‖ ^ 2} =
      Function.uncurry ⁻¹' E := by
    ext x
    change (B + 2) * w < (∑ i, ∑ j, ‖originalRectangularNoise θ x i j‖ ^ 2) ↔
      B + 2 < rawEnergyAverage w θ' (Function.uncurry x)
    rw [← rectangular_noise_normalized_energy, lt_div_iff₀ (by exact_mod_cast hw : (0 : ℝ) < w)]
  rw [hSet, show (Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws (tags i j)).law))).real
    (Function.uncurry ⁻¹' E) = (Measure.pi (fun p => (laws (tags' p)).law)).real E from hEq]
  apply original_noise_energy_probability_bound laws tags' hw _ θ' hB (fun p => hθ p.1 p.2)
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using Nat.mul_le_mul_right w hm

end PeriodicBands
