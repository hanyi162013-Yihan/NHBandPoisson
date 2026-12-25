module

public import PeriodicBands.ComplexGaussianTripleSampling

/-! # Actual nonidentical matching Gaussian arrays are independent real-linear row readouts -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

def gaussianTripleCoordinateRow (d : ℕ) (j : Fin d) : (Fin (d * 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x k := x (finProdFinEquiv (j, k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matchingComplexGaussianRowLabel {d : ℕ} (laws : Fin d → CenteredUnitLaw) (j : Fin d) :
    (Fin (d * 3) → ℝ) →ₗ[ℝ] ℂ :=
  (matchingComplexGaussianTripleMap (laws j)).comp (gaussianTripleCoordinateRow d j)

def matchingComplexGaussianArray {n d : ℕ} (laws : Fin n → Fin d → CenteredUnitLaw)
    (x : Fin n → Fin (d * 3) → ℝ) : Fin n → Fin d → ℂ :=
  fun i j => matchingComplexGaussianRowLabel (laws i) j (x i)

theorem matching_complex_gaussian_array_continuous {n d : ℕ}
    (laws : Fin n → Fin d → CenteredUnitLaw) : Continuous (matchingComplexGaussianArray laws) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (matchingComplexGaussianRowLabel (laws i) j).continuous_of_finiteDimensional.comp (continuous_apply i)

theorem matching_complex_gaussian_row_measurePreserving {d : ℕ} (laws : Fin d → CenteredUnitLaw) :
    MeasurePreserving (fun x : Fin (d * 3) → ℝ => fun j => matchingComplexGaussianRowLabel laws j x)
      (Measure.pi (fun _ : Fin (d * 3) => gaussianReal 0 1))
      (Measure.pi (fun j => (matchingComplexGaussianLaw (laws j)).law)) := by
  have hEntry := measurePreserving_pi
    (fun _ : Fin d => Measure.pi (fun _ : Fin 3 => gaussianReal 0 1))
    (fun j => (matchingComplexGaussianLaw (laws j)).law)
    (fun j => matching_complex_gaussian_triple_measurePreserving (laws j))
  exact hEntry.comp (gaussian_triple_group_readout_measurePreserving d)

theorem matching_complex_gaussian_array_measurePreserving {n d : ℕ}
    (laws : Fin n → Fin d → CenteredUnitLaw) :
    MeasurePreserving (matchingComplexGaussianArray laws)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (d * 3) => gaussianReal 0 1)))
      (Measure.pi (fun i => Measure.pi (fun j => (matchingComplexGaussianLaw (laws i j)).law))) :=
  measurePreserving_pi _ _ (fun i => matching_complex_gaussian_row_measurePreserving (laws i))

end PeriodicBands
