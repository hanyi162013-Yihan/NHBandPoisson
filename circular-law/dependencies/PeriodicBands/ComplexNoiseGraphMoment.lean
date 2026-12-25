module

public import PeriodicBands.GraphEnergyHadamard
public import PeriodicBands.ComplexAugmentedRowEnergy

/-! # The original independent finite-variance noise has an exponential graph-volume moment -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem complex_noise_graph_exponential_moment {m w : ℕ}
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    Integrable (fun x => Real.exp (2 * rectangularGraphLogVolume (complexRectangularNoise θ x))) μ ∧
      (∫ x, Real.exp (2 * rectangularGraphLogVolume (complexRectangularNoise θ x)) ∂μ) ≤
        ∏ i, (1 + ∑ j, ‖θ i j‖ ^ 2 / w) := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let F := fun (i : Fin m) (x : Fin w → ℂ) => complexAugmentedRowEnergy (θ i) x
  let E := fun x => Real.exp (2 * rectangularGraphLogVolume (complexRectangularNoise θ x))
  have hEach (i : Fin m) : Integrable (F i) (Measure.pi (fun j => (laws i j).law)) :=
    complex_augmented_row_energy_integrable (laws i) (θ i)
  have hProdInt : Integrable (fun x => ∏ i, F i (x i)) μ := Integrable.fintype_prod hEach
  have hProdMean : (∫ x, ∏ i, F i (x i) ∂μ) = ∏ i, (1 + ∑ j, ‖θ i j‖ ^ 2 / w) := by
    rw [integral_fintype_prod_eq_prod F]
    simp only [F, complex_augmented_row_energy_mean]
  have hDom (x : Fin m → Fin w → ℂ) : E x ≤ ∏ i, F i (x i) := by
    dsimp only [E]
    rw [exp_twice_rectangular_graph_volume]
    apply (rectangular_graph_energy_hadamard (complexRectangularNoise θ x)).trans_eq
    apply Finset.prod_congr rfl
    intro i _
    exact (complex_augmented_row_energy_eq_noise_row θ x i).symm
  have hMeas : Measurable E := by
    have hEq : E = fun x => (1 + complexRectangularNoise θ x * (complexRectangularNoise θ x).conjTranspose).det.re :=
      funext (fun x => exp_twice_rectangular_graph_volume (complexRectangularNoise θ x))
    rw [hEq]
    have hNoise := complex_rectangular_noise_continuous θ
    have hGram : Continuous (fun x =>
        1 + complexRectangularNoise θ x * (complexRectangularNoise θ x).conjTranspose) :=
      continuous_const.add (hNoise.matrix_mul hNoise.matrix_conjTranspose)
    exact (Complex.continuous_re.comp hGram.matrix_det).measurable
  have hInt : Integrable E μ := hProdInt.mono' hMeas.aestronglyMeasurable (ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hDom x))
  exact ⟨hInt, (integral_mono hInt hProdInt hDom).trans_eq hProdMean⟩

theorem complex_noise_graph_exponential_moment_row_budget {m w : ℕ}
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hRow : ∀ i, (∑ j, ‖θ i j‖ ^ 2 / w) ≤ B) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    Integrable (fun x => Real.exp (2 * rectangularGraphLogVolume (complexRectangularNoise θ x))) μ ∧
      (∫ x, Real.exp (2 * rectangularGraphLogVolume (complexRectangularNoise θ x)) ∂μ) ≤ (1 + B) ^ m := by
  have h := complex_noise_graph_exponential_moment laws θ
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ ∏ _i : Fin m, (1 + B) := Finset.prod_le_prod₀
      (fun _ _ => by positivity) (fun i _ => by linarith [hRow i])
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end PeriodicBands
