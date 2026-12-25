module

public import PeriodicBands.TiltSimilarity
public import PeriodicBands.RealEntryLaw
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Unconditional energy of the original flat band matrix

This is the identity `E ‖H‖²_HS / N = 1` used in (3.7), on the
original iid array. The law may have atoms, including an atom at zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable

abbrev OriginalArray (n : ℕ) := (Fin (n + 1) × Fin (n + 1)) → ℝ

def originalArrayMeasure (L : RealEntryLaw) (n : ℕ) : Measure (OriginalArray n) :=
  Measure.pi (fun _ => L.law)

instance originalArrayMeasure_probability (L : RealEntryLaw) (n : ℕ) :
    IsProbabilityMeasure (originalArrayMeasure L n) := by
  unfold originalArrayMeasure
  infer_instance

theorem originalArray_coordinate_square_integrable (L : RealEntryLaw) (n : ℕ)
    (i j : Fin (n + 1)) : Integrable (fun x : OriginalArray n => x (i, j) ^ 2) (originalArrayMeasure L n) := by
  exact (measurePreserving_eval (fun _ : Fin (n + 1) × Fin (n + 1) => L.law) (i, j)).integrable_comp_of_integrable
    L.square_integrable

theorem originalArray_coordinate_second_moment (L : RealEntryLaw) (n : ℕ) (i j : Fin (n + 1)) :
    (∫ x : OriginalArray n, x (i, j) ^ 2 ∂originalArrayMeasure L n) = 1 := by
  have h := EllipticLaw.integral_comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin (n + 1) × Fin (n + 1) => L.law) (i, j))
    (g := fun x : ℝ => x ^ 2) (by fun_prop)
  exact h.trans L.variance

theorem completeBand_row_card {n W : ℕ} (hSize : 2 * W + 1 ≤ n + 1) (i : Fin (n + 1)) :
    (Finset.univ.filter (fun j => OnCompleteBand n W i j)).card = 2 * W + 1 := by
  classical
  have hSet : Finset.univ.filter (fun j => OnCompleteBand n W i j) =
      Finset.univ.image (fun k : BandStep W => i + stepOffset n W k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  rw [hSet, Finset.card_image_of_injective _ (fun k l h => stepOffset_injective hSize (add_left_cancel h))]
  simp [BandStep]

theorem original_uniform_entry_square_integrable (L : RealEntryLaw) (n W : ℕ) (i j : Fin (n + 1)) :
    Integrable (fun x : OriginalArray n => (uniformRealBandMatrix n W (fun i j => x (i, j)) i j) ^ 2)
      (originalArrayMeasure L n) := by
  classical
  by_cases h : OnCompleteBand n W i j
  · simpa only [uniformRealBandMatrix, if_pos h, div_pow] using
      (originalArray_coordinate_square_integrable L n i j).div_const (Real.sqrt (2 * W + 1) ^ 2)
  · simp only [uniformRealBandMatrix, if_neg h, zero_pow (by norm_num : 2 ≠ 0)]
    exact integrable_const _

theorem original_uniform_entry_second_moment (L : RealEntryLaw) (n W : ℕ) (i j : Fin (n + 1)) :
    (∫ x : OriginalArray n, (uniformRealBandMatrix n W (fun i j => x (i, j)) i j) ^ 2
      ∂originalArrayMeasure L n) = if OnCompleteBand n W i j then (1 : ℝ) / (2 * W + 1) else 0 := by
  classical
  by_cases h : OnCompleteBand n W i j
  · simp only [uniformRealBandMatrix, if_pos h, div_pow, integral_div,
      originalArray_coordinate_second_moment, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * W + 1 by positivity)]
  · simp [uniformRealBandMatrix, h]

def squaredFrobeniusEnergy {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, (X i j) ^ 2

theorem original_uniform_row_energy_expectation (L : RealEntryLaw) {n W : ℕ}
    (hSize : 2 * W + 1 ≤ n + 1) (i : Fin (n + 1)) :
    (∫ x : OriginalArray n, ∑ j, (uniformRealBandMatrix n W (fun i j => x (i, j)) i j) ^ 2
      ∂originalArrayMeasure L n) = 1 := by
  classical
  rw [integral_finsetSum _ (fun j _ => original_uniform_entry_square_integrable L n W i j)]
  simp only [original_uniform_entry_second_moment, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, completeBand_row_card hSize]
  push_cast
  field_simp

theorem original_uniform_energy_expectation (L : RealEntryLaw) {n W : ℕ}
    (hSize : 2 * W + 1 ≤ n + 1) :
    (∫ x : OriginalArray n, squaredFrobeniusEnergy (uniformRealBandMatrix n W (fun i j => x (i, j)))
      ∂originalArrayMeasure L n) = n + 1 := by
  simp only [squaredFrobeniusEnergy]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => original_uniform_entry_square_integrable L n W i j))]
  simp [original_uniform_row_energy_expectation L hSize]

theorem original_uniform_normalized_energy_expectation (L : RealEntryLaw) {n W : ℕ}
    (hSize : 2 * W + 1 ≤ n + 1) :
    (∫ x : OriginalArray n, squaredFrobeniusEnergy (uniformRealBandMatrix n W (fun i j => x (i, j))) / (n + 1)
      ∂originalArrayMeasure L n) = 1 := by
  rw [integral_div, original_uniform_energy_expectation L hSize]
  exact div_self (by positivity)

end PeriodicBands
