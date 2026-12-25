module

public import PeriodicBands.OriginalRegularizedMoments
public import PeriodicBands.PrincipalOutsideEnergy

/-! # The exact Frobenius budget of independent real entries with arbitrary amplitudes -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def originalAmplitudeMatrix {ι : Type*} (a t : ι → ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => ((a i j * t i j : ℝ) : ℂ)

theorem original_amplitude_matrix_measurable {ι : Type*} [Fintype ι] (a : ι → ι → ℝ) :
    Measurable (originalAmplitudeMatrix a) := by
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun t : ι → ι → ℝ => ((a i j * t i j : ℝ) : ℂ))
  fun_prop

theorem original_amplitude_entry_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (laws : ι → ι → RealEntryLaw) (a : ι → ι → ℝ) (i j : ι) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    Integrable (fun t => ‖originalAmplitudeMatrix a t i j‖ ^ 2) μ ∧
      (∫ t, ‖originalAmplitudeMatrix a t i j‖ ^ 2 ∂μ) = a i j ^ 2 := by
  let flatLaws := fun p : ι × ι => laws p.1 p.2
  have hFlat := independent_rows_uncurry_measurePreserving (fun p : ι × ι => (flatLaws p).law)
  have hi := hFlat.integrable_comp_of_integrable (original_flat_coordinate_square_integrable flatLaws (i, j))
  have he := integral_comp_measurePreserving hFlat
    (original_flat_coordinate_square_integrable flatLaws (i, j)).aestronglyMeasurable
  have hm : (∫ t : ι → ι → ℝ, t i j ^ 2 ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) = 1 := by
    exact he.trans (original_flat_coordinate_square_mean flatLaws (i, j))
  dsimp only
  simp only [originalAmplitudeMatrix, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hm, mul_one]

theorem original_amplitude_matrix_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (laws : ι → ι → RealEntryLaw) (a : ι → ι → ℝ) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    Integrable (fun t => matrixFrobeniusSq (originalAmplitudeMatrix a t)) μ ∧
      (∫ t, matrixFrobeniusSq (originalAmplitudeMatrix a t) ∂μ) = ∑ i, ∑ j, a i j ^ 2 := by
  have hi : Integrable (fun t => matrixFrobeniusSq (originalAmplitudeMatrix a t))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (original_amplitude_entry_square laws a i j).1))
  refine ⟨hi, ?_⟩
  unfold matrixFrobeniusSq
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (original_amplitude_entry_square laws a i j).1))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (original_amplitude_entry_square laws a i j).1)]
  exact Finset.sum_congr rfl (fun j _ => (original_amplitude_entry_square laws a i j).2)

theorem original_amplitude_energy_readout {ι Λ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Λ] (μ : Measure Λ) (laws : ι → ι → RealEntryLaw) (a : ι → ι → ℝ)
    (t : Λ → ι → ι → ℝ)
    (hRead : MeasurePreserving t μ (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))) :
    Integrable (fun q => matrixFrobeniusSq (originalAmplitudeMatrix a (t q))) μ ∧
      (∫ q, matrixFrobeniusSq (originalAmplitudeMatrix a (t q)) ∂μ) = ∑ i, ∑ j, a i j ^ 2 := by
  have h := original_amplitude_matrix_energy laws a
  refine ⟨hRead.integrable_comp_of_integrable h.1, ?_⟩
  exact (integral_comp_measurePreserving hRead h.1.aestronglyMeasurable).trans h.2

end PeriodicBands
