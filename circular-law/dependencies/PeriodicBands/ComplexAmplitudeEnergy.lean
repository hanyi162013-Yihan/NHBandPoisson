module

public import PeriodicBands.ComplexRowOrthonormalLabels
public import PeriodicBands.PrincipalOutsideEnergy

/-! # The exact Frobenius budget of independent real entries with arbitrary amplitudes -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def complexAmplitudeMatrix {ι : Type*} (a t : ι → ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => a i j * t i j

theorem complex_amplitude_matrix_measurable {ι : Type*} [Fintype ι] (a : ι → ι → ℂ) :
    Measurable (complexAmplitudeMatrix a) := by
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun t : ι → ι → ℂ => a i j * t i j)
  fun_prop

theorem complex_amplitude_entry_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (laws : ι → ι → CenteredUnitLaw) (a : ι → ι → ℂ) (i j : ι) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    Integrable (fun t => ‖complexAmplitudeMatrix a t i j‖ ^ 2) μ ∧
      (∫ t, ‖complexAmplitudeMatrix a t i j‖ ^ 2 ∂μ) = ‖a i j‖ ^ 2 := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  have hMP := (measurePreserving_eval (fun j => (laws i j).law) j).comp
    (measurePreserving_eval (fun i => Measure.pi (fun j => (laws i j).law)) i)
  have hi : Integrable (fun t : ι → ι → ℂ => ‖t i j‖ ^ 2) μ :=
    hMP.integrable_comp_of_integrable (laws i j).square_integrable
  have hm : (∫ t : ι → ι → ℂ, ‖t i j‖ ^ 2 ∂μ) = 1 :=
    (integral_comp_measurePreserving hMP (g := fun x : ℂ => ‖x‖ ^ 2) (by fun_prop)).trans
      (laws i j).variance
  dsimp only
  simp only [complexAmplitudeMatrix, norm_mul, mul_pow]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hm, mul_one]

theorem complex_amplitude_matrix_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (laws : ι → ι → CenteredUnitLaw) (a : ι → ι → ℂ) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    Integrable (fun t => matrixFrobeniusSq (complexAmplitudeMatrix a t)) μ ∧
      (∫ t, matrixFrobeniusSq (complexAmplitudeMatrix a t) ∂μ) = ∑ i, ∑ j, ‖a i j‖ ^ 2 := by
  have hi : Integrable (fun t => matrixFrobeniusSq (complexAmplitudeMatrix a t))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (complex_amplitude_entry_square laws a i j).1))
  refine ⟨hi, ?_⟩
  unfold matrixFrobeniusSq
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (complex_amplitude_entry_square laws a i j).1))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (complex_amplitude_entry_square laws a i j).1)]
  exact Finset.sum_congr rfl (fun j _ => (complex_amplitude_entry_square laws a i j).2)

theorem complex_amplitude_energy_readout {ι Λ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Λ] (μ : Measure Λ) (laws : ι → ι → CenteredUnitLaw) (a : ι → ι → ℂ)
    (t : Λ → ι → ι → ℂ)
    (hRead : MeasurePreserving t μ (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))) :
    Integrable (fun q => matrixFrobeniusSq (complexAmplitudeMatrix a (t q))) μ ∧
      (∫ q, matrixFrobeniusSq (complexAmplitudeMatrix a (t q)) ∂μ) = ∑ i, ∑ j, ‖a i j‖ ^ 2 := by
  have h := complex_amplitude_matrix_energy laws a
  refine ⟨hRead.integrable_comp_of_integrable h.1, ?_⟩
  exact (integral_comp_measurePreserving hRead h.1.aestronglyMeasurable).trans h.2

end PeriodicBands
