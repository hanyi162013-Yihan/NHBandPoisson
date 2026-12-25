module

public import NHBandPoisson.CrossoverCyclicComplexShearFreezing
public import NHBandPoisson.CrossoverShearReturnDensity

/-! The matrix prefix path and the proper complex Schur row use the
same coordinates after reassociating the two real components. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (l+1)
local notation "U" => I×Fin 2
local notation "M" => Matrix I I ℂ
local notation "P" => C(unitInterval,EuclideanSpace ℝ U)

set_option maxHeartbeats 3700000 in
theorem crossoverGaussianBlockPrefixPath_reindex_shearRow
    (E : J→M) (z : EuclideanSpace ℝ ((J×I)×Fin 2)) :
    let e := (Equiv.prodAssoc J I (Fin 2)).symm
    crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
      (euclideanCoordinateReadout e z)=
      crossoverGaussianRowDriverPath (crossoverProperComplexRealMatrixPath (crossoverShearRowPrefixMatrix E)) z := by
  intro e
  let A := crossoverGaussianBlockPrefixMatrix (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
  let B := crossoverProperComplexRealMatrixPath (crossoverShearRowPrefixMatrix E)
  ext t a
  change (A t *ᵥ (euclideanCoordinateReadout e z).ofLp) a=(B t *ᵥ z.ofLp) a
  unfold Matrix.mulVec dotProduct
  apply Fintype.sum_equiv e
  intro i
  rw [show (euclideanCoordinateReadout e z).ofLp i=z.ofLp (e i) from rfl]
  congr 1
  let c := quadraticRingPrefixWeight (l+1) (t:ℝ) i.1
  change gaussianComplexMatrixRealification (E i.1)ᴴ a i.2*c=
    gaussianComplexMatrixRealification (crossoverShearRowPrefixMatrix E t) a (e i)
  have he : e i=((i.1,i.2.1),i.2.2) := rfl
  rw [he]
  unfold gaussianComplexMatrixRealification
  dsimp only
  simp only [crossoverShearRowPrefixMatrix_apply,ginibreRowConstraintMatrix,
    Matrix.conjTranspose_apply,starRingEnd_apply]
  split_ifs <;> simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,sub_zero] <;> ring

theorem crossoverShearRowFreePathLaw_eq_cyclicBlock
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W)
    (E : J→M) :
    let K := ginibreCyclicComplexRowCovariance l q W
    let μ := multivariateGaussian (0:EuclideanSpace ℝ (J×U)) (crossoverCyclicProperComplexDriverCovariance k l q W)
    let T := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
    crossoverShearRowFreePathLaw K E=observationLaw μ T.continuous.measurable := by
  intro K μ T
  let e := (Equiv.prodAssoc J I (Fin 2)).symm
  let S := K ⊗ₖ (1:M)
  let A := crossoverProperComplexRealMatrixPath (crossoverShearRowPrefixMatrix E)
  apply ProbabilityMeasure.toMeasure_injective
  change (gaussianProperComplex S).map (crossoverGaussianRowDriverPath A)=μ.map T
  have h := map_crossoverCyclicProperComplexDriver k l hq hδ hBulk hW
  dsimp only at h
  change (gaussianProperComplex S).map (euclideanCoordinateReadout e)=μ at h
  rw [← h,Measure.map_map T.continuous.measurable (euclideanCoordinateReadout e).continuous.measurable]
  congr 1
  funext z
  exact (crossoverGaussianBlockPrefixPath_reindex_shearRow E z).symm

end NHBandPoisson
