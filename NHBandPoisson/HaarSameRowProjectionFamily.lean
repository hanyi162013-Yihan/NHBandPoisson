module

public import NHBandPoisson.ComplexProjectionGram
public import NHBandPoisson.ScaledSpherePairGaussianReadout

/-! The same Haar row applied to a finite family of directions is
a vector of circular-Gaussian projections divided by one radial factor. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def projectionFamilySquaredShares {J : Type*} [Fintype J] (a : I → J → ℂ) (x : J → ℂ) : I → ℝ :=
  fun j ↦ ‖complexProjectionFamily a x j‖ ^ 2

theorem continuous_projectionFamilySquaredShares {J : Type*} [Fintype J] (a : I → J → ℂ) :
    Continuous (projectionFamilySquaredShares a) :=
  continuous_pi fun i ↦ (continuous_finsetSum _ fun j _ ↦ (continuous_const (y := conj (a i j))).mul
    (continuous_apply j)).norm.pow 2

theorem continuous_projectionFamilySquaredShares_joint {J : Type*} [Fintype J] :
    Continuous (fun p : (I → J → ℂ) × (J → ℂ) ↦ projectionFamilySquaredShares p.1 p.2) := by
  apply continuous_pi
  intro i
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum
  intro j _
  exact (Complex.continuous_conj.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).mul
    ((continuous_apply j).comp continuous_snd)

def scaledHaarSameRowProjectionFamily (n : ℕ) (a : I → Fin (n + 2) → ℂ)
    (i : Fin (n + 2)) (U : ComplexUnitary (Fin (n + 2))) : I → ℝ :=
  fun j ↦ ((n + 2 : ℕ) : ℝ) * unitaryRotatedCoordinateShare (a j) i U

theorem continuous_scaledHaarSameRowProjectionFamily (n : ℕ) (a : I → Fin (n + 2) → ℂ) (i : Fin (n + 2)) :
    Continuous (scaledHaarSameRowProjectionFamily n a i) :=
  continuous_pi fun j ↦ (continuous_unitaryRotatedCoordinateShare (a j) i).const_mul _

def normalizedProjectionFamily (n : ℕ) (a : I → Fin (n + 2) → ℂ) (x : Fin (n + 2) → ℂ) : I → ℝ :=
  fun j ↦ projectionFamilySquaredShares a x j / gaussianDirectionAverage x

theorem measurable_normalizedProjectionFamily (n : ℕ) (a : I → Fin (n + 2) → ℂ) :
    Measurable (normalizedProjectionFamily n a) :=
  Measurable.of_eval fun j ↦ ((measurable_pi_apply j).comp (continuous_projectionFamilySquaredShares a).measurable).div
    (measurable_gaussianDirectionAverage _)

theorem measurable_normalizedProjectionFamily_joint (n : ℕ) :
    Measurable (fun p : (I → Fin (n + 2) → ℂ) × (Fin (n + 2) → ℂ) ↦ normalizedProjectionFamily n p.1 p.2) := by
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply j).comp continuous_projectionFamilySquaredShares_joint.measurable).div
    ((measurable_gaussianDirectionAverage _).comp measurable_snd)

theorem scaledHaarSameRowProjectionFamily_eq_conjugate_row (n : ℕ) (a : I → Fin (n + 2) → ℂ)
    (i : Fin (n + 2)) (U : ComplexUnitary (Fin (n + 2))) :
    scaledHaarSameRowProjectionFamily n a i U =
      fun j ↦ ((n + 2 : ℕ) : ℝ) * projectionFamilySquaredShares a (fun k ↦ conj (U.val i k)) j := by
  funext j
  unfold scaledHaarSameRowProjectionFamily unitaryRotatedCoordinateShare projectionFamilySquaredShares complexProjectionFamily
  congr 2
  change ‖∑ k, U.val i k * a j k‖ = ‖∑ k, conj (a j k) * conj (U.val i k)‖
  rw [show (∑ k, conj (a j k) * conj (U.val i k)) = conj (∑ k, U.val i k * a j k) by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, mul_comm], Complex.norm_conj]

theorem map_scaledHaarSameRowProjectionFamily_eq_normalized (n : ℕ)
    (a : I → Fin (n + 2) → ℂ) (i : Fin (n + 2)) :
    (complexUnitaryHaar (Fin (n + 2))).map (scaledHaarSameRowProjectionFamily n a i) =
      (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian (1 / 2))).map (normalizedProjectionFamily n a) := by
  let R (U : ComplexUnitary (Fin (n + 2))) := fun k ↦ conj (U.val i k)
  let T (x : Fin (n + 2) → ℂ) := fun j ↦ ((n + 2 : ℕ) : ℝ) * projectionFamilySquaredShares a x j
  have hR : Measurable R := Measurable.of_eval fun k ↦ Complex.continuous_conj.measurable.comp
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_subtype_coe))
  have hT : Measurable T := Measurable.of_eval fun j ↦ measurable_const.mul
    ((measurable_pi_apply j).comp (continuous_projectionFamilySquaredShares a).measurable)
  rw [show scaledHaarSameRowProjectionFamily n a i = T ∘ R from
    funext (scaledHaarSameRowProjectionFamily_eq_conjugate_row n a i),
    ← Measure.map_map hT hR,
    show (complexUnitaryHaar (Fin (n + 2))).map R = kernelSphereLaw (Fin (n + 2)) from
      map_complexUnitaryHaar_conjugated_row_eq_kernelSphereLaw i,
    kernelSphereLaw, Measure.map_map hT measurable_normalizedGaussianDirection]
  congr 1
  funext x j
  exact congrArg Prod.snd (scale_sphereCoordinateProjectionSharePair_normalized_eq_divide (n + 1) (a j) x)

end NHBandPoisson
