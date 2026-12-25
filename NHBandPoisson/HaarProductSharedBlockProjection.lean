module

public import NHBandPoisson.HaarSameRowProjectionFamily
public import NHBandPoisson.EigenlineBlockDirectionLaw

/-! Independent Haar rotations of several blocks produce independent
Gaussian arrays by block, with a common radial factor for all marks
that use the same block. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
variable {n L : ℕ}

def gaussianBlockArrayLaw (n L : ℕ) : Measure (Fin L → Fin (n + 2) → ℂ) :=
  Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2)))

instance (n L : ℕ) : IsProbabilityMeasure (gaussianBlockArrayLaw n L) := by
  unfold gaussianBlockArrayLaw
  infer_instance

def normalizedSharedBlockProjectionFamily
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) (x : Fin L → Fin (n + 2) → ℂ) : I → ℝ :=
  fun j ↦ normalizedProjectionFamily n a (x (b j)) j

theorem measurable_normalizedSharedBlockProjectionFamily
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) :
    Measurable (normalizedSharedBlockProjectionFamily b a) :=
  Measurable.of_eval fun j ↦ (measurable_pi_apply j).comp
    ((measurable_normalizedProjectionFamily n a).comp (measurable_pi_apply (b j)))

def scaledHaarSharedBlockProjectionFamily (b : I → Fin L) (a : I → Fin (n + 2) → ℂ)
    (i : Fin L → Fin (n + 2)) (U : BlockUnitaryFamily (n + 2) L) : I → ℝ :=
  fun j ↦ ((n + 2 : ℕ) : ℝ) * unitaryRotatedCoordinateShare (a j) (i (b j)) (U (b j))

set_option maxHeartbeats 2300000 in
theorem map_scaledHaarSharedBlockProjectionFamily
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) (i : Fin L → Fin (n + 2)) :
    (blockUnitaryHaar (n + 2) L).map (scaledHaarSharedBlockProjectionFamily b a i) =
      (gaussianBlockArrayLaw n L).map (normalizedSharedBlockProjectionFamily b a) := by
  let C := Fin (n + 2) → ℂ
  let ν := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin (n + 2)))
  let Q (U : BlockUnitaryFamily (n + 2) L) (k : Fin L) : C := fun j ↦ conj ((U k).val (i k) j)
  let R (x : Fin L → C) k := normalizedGaussianDirection (x k)
  let T (x : Fin L → C) : I → ℝ := fun j ↦ ((n + 2 : ℕ) : ℝ) * projectionFamilySquaredShares a (x (b j)) j
  have hRow (k : Fin L) : MeasurePreserving (fun U : ComplexUnitary (Fin (n + 2)) ↦ fun j ↦ conj (U.val (i k) j))
      (complexUnitaryHaar (Fin (n + 2))) (kernelSphereLaw (Fin (n + 2))) := by
    refine ⟨Measurable.of_eval fun j ↦ Complex.continuous_conj.measurable.comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply (i k)).comp measurable_subtype_coe)), ?_⟩
    exact map_complexUnitaryHaar_conjugated_row_eq_kernelSphereLaw (i k)
  have hQ : MeasurePreserving Q (blockUnitaryHaar (n + 2) L) ν :=
    measurePreserving_pi _ _ hRow
  have hR : MeasurePreserving R (gaussianBlockArrayLaw n L) ν :=
    measurePreserving_pi _ _ fun _ ↦ ⟨measurable_normalizedGaussianDirection, rfl⟩
  have hT : Measurable T := Measurable.of_eval fun j ↦ measurable_const.mul
    ((measurable_pi_apply j).comp ((continuous_projectionFamilySquaredShares a).measurable.comp
      (measurable_pi_apply (b j))))
  have hH : scaledHaarSharedBlockProjectionFamily b a i = T ∘ Q := by
    funext U j
    exact congrFun (scaledHaarSameRowProjectionFamily_eq_conjugate_row n a (i (b j)) (U (b j))) j
  have hG : normalizedSharedBlockProjectionFamily b a = T ∘ R := by
    funext x j
    exact (congrArg Prod.snd (scale_sphereCoordinateProjectionSharePair_normalized_eq_divide
      (n + 1) (a j) (x (b j)))).symm
  rw [hH, hG, ← Measure.map_map hT hQ.measurable, ← Measure.map_map hT hR.measurable, hQ.map_eq, hR.map_eq]

end NHBandPoisson
