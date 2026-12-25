module

public import NHBandPoisson.GaussianRowGramNonsingular
public import NHBandPoisson.GaussianUnitary

/-! An independent circular Gaussian matrix has the same orthonormal
row-frame law as the corresponding Haar unitary rows after polar normalization. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Matrix ComplexOrder NNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem measurePreserving_circularGaussianRowArray_mul_unitary (σ : ℝ≥0) (U : ComplexUnitary J) :
    MeasurePreserving (fun z : Matrix I J ℂ ↦ z * U.val)
      (circularGaussianRowArrayLaw I J σ) (circularGaussianRowArrayLaw I J σ) := by
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let F (x : J → ℂ) := U.valᵀ *ᵥ x
  have hF : MeasurePreserving F μ μ :=
    ⟨(continuous_const.matrix_mulVec continuous_id).measurable,
      map_circularGaussian_pi_mulVec σ U.valᵀ (transpose_mul_conjTranspose_eq_one U.val (complexUnitary_conjTranspose_mul U))⟩
  have hP : MeasurePreserving (fun z : I → J → ℂ ↦ fun i ↦ F (z i))
      (circularGaussianRowArrayLaw I J σ) (circularGaussianRowArrayLaw I J σ) :=
    measurePreserving_pi _ _ fun _ ↦ hF
  have hEq : (fun z : Matrix I J ℂ ↦ z * U.val) = fun z i ↦ F (z i) := by
    funext z i
    change z i ᵥ* U.val = U.valᵀ *ᵥ z i
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rwa [hEq]

set_option maxHeartbeats 2500000 in
theorem map_gaussianRows_polarNormalized_eq_haarRowFrame {σ : ℝ≥0} (hσ : σ ≠ 0) (e : I ↪ J) :
    (circularGaussianRowArrayLaw I J σ).map polarNormalizedComplexRows =
      (complexUnitaryHaar J).map (unitaryRowFrame e) := by
  let ν := circularGaussianRowArrayLaw I J σ
  let F := polarNormalizedComplexRows (I := I) (J := J)
  let μ := ν.map F
  have hF : Measurable F := measurable_polarNormalizedComplexRows
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hSupp : ∀ᵐ R ∂μ, R * Rᴴ = 1 := by
    have hSet : MeasurableSet {R : Matrix I J ℂ | R * Rᴴ = 1} :=
      (isClosed_eq (show Continuous (fun R : Matrix I J ℂ ↦ R * Rᴴ) from continuous_complexRowGram)
        continuous_const).measurableSet
    apply (ae_map_iff hF.aemeasurable hSet).mpr
    filter_upwards [ae_gaussianRowArray_complexRowGram_det_isUnit hσ e] with z hz
    exact polarNormalizedComplexRows_mul_conjTranspose z hz
  have hInv (U : ComplexUnitary J) : μ.map (fun R ↦ R * U.val) = μ := by
    let T (R : Matrix I J ℂ) := R * U.val
    have hT : Measurable T := (continuous_id.matrix_mul continuous_const).measurable
    have hCom : T ∘ F = F ∘ T := funext fun R ↦ (polarNormalizedComplexRows_mul_unitary R U).symm
    change (ν.map F).map T = ν.map F
    rw [Measure.map_map hT hF, hCom, ← Measure.map_map hF hT,
      (measurePreserving_circularGaussianRowArray_mul_unitary (I := I) σ U).map_eq]
  exact eq_map_unitaryRowFrame_of_prob_right_invariant e μ hSupp hInv

end NHBandPoisson
