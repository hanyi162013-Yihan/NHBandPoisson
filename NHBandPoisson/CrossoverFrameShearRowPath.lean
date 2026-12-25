module

public import NHBandPoisson.CrossoverProperComplexRowPath
public import NHBandPoisson.GinibreFrameGaussianRowRegression
public import NHBandPoisson.CrossoverShearWeightMesh

/-! Weighted Gaussian prefixes of an actual frozen triangular shear row.
The terminal projection uses the same constraint as the finite Schur integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ComplexConjugate Kronecker BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "M" => Matrix I I ℂ

def crossoverShearRowPrefixMatrix (E : J→M) : C(unitInterval,Matrix I (J×I) ℂ) :=
  ⟨fun t a p ↦ (quadraticRingPrefixWeight (n+1) (t:ℝ) p.1:ℂ) * ginibreRowConstraintMatrix E a p,
    continuous_matrix fun _ p ↦
      ((Complex.continuous_ofReal.comp ((continuous_quadraticRingPrefixWeight (n+1) p.1).comp
        continuous_subtype_val)).mul continuous_const)⟩

theorem crossoverShearRowPrefixMatrix_apply (E : J→M) (t : unitInterval) (a : I) (p : J×I) :
    crossoverShearRowPrefixMatrix E t a p =
      (quadraticRingPrefixWeight (n+1) (t:ℝ) p.1:ℂ)*ginibreRowConstraintMatrix E a p := rfl

theorem crossoverShearRowPrefixMatrix_mulVec (E : J→M) (t : unitInterval) (x : J×I→ℂ) :
    crossoverShearRowPrefixMatrix E t *ᵥ x =
      ∑ i : J,(quadraticRingPrefixWeight (n+1) (t:ℝ) i:ℂ) •
        ((E i)ᴴ *ᵥ fun b ↦ x (i,b)) := by
  funext a
  simp only [Matrix.mulVec,dotProduct,crossoverShearRowPrefixMatrix_apply,
    ginibreRowConstraintMatrix,Finset.sum_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Fintype.sum_prod_type,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem crossoverShearRowPrefixMatrix_one (E : J→M) :
    crossoverShearRowPrefixMatrix E 1=ginibreRowConstraintMatrix E := by
  have h (i : J) : quadraticRingPrefixWeight (n+1) 1 i=1 := by
    unfold quadraticRingPrefixWeight
    rw [mul_one,min_eq_left]
    have hi : (i.val:ℝ)+1≤((n+1:ℕ):ℝ) := by exact_mod_cast i.isLt
    exact le_max_of_le_right (by linarith only [hi])
  ext a p
  simp only [crossoverShearRowPrefixMatrix_apply]
  change ((quadraticRingPrefixWeight (n+1) 1 p.1:ℝ):ℂ)*ginibreRowConstraintMatrix E a p=_
  rw [h,Complex.ofReal_one,one_mul]

set_option maxHeartbeats 7600000 in
theorem crossoverFrameShearRowPath_terminalProjection
    (K : Matrix J J ℂ) (hK : K.PosDef)
    (a : Fin n→ℝ) (x : Fin n→HermitianMatrixCoordinates k) :
    let E := ginibreFrameClosingRowWeight a x
    let S := K ⊗ₖ (1:M)
    let A := crossoverProperComplexRealMatrixPath (crossoverShearRowPrefixMatrix E)
    let T := gaussianProperComplexRealCovariance S
    let P := gaussianConstraintResidual S (ginibreRowConstraintMatrix E)
    let B := gaussianMatrixReadout (gaussianComplexMatrixRealification (ginibreRowConstraintMatrix E))
    let U := crossoverGaussianRowDriverPath A
    let C := crossoverMatrixRowEndpointCrossMoment (crossoverGaussianRowDriverLaw A T)
    let F (z : EuclideanSpace ℝ ((J×I)×Fin 2)) :=
      crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient C) (U z)
    (∀ z,F z 1=0) ∧ IndepFun F B (gaussianProperComplex S) ∧
      (gaussianProperComplex S).map F=(gaussianProperComplex (P*S*Pᴴ)).map U ∧
      (gaussianProperComplex S).map B=gaussianProperComplex (∑ i,∑ j,K i j • ((E i)ᴴ*E j)) := by
  intro E S A T P B U C F
  have hS : S.PosDef := hK.kronecker Matrix.PosDef.one
  have hFrozen := ginibreFrameFrozenRow_regression K hK a x
  have hQ : (gaussianConstraintCovariance S (crossoverShearRowPrefixMatrix E 1)).PosDef := by
    rw [crossoverShearRowPrefixMatrix_one]
    exact hFrozen.1
  obtain ⟨_,hPin,hIndependent,hProjection⟩ :=
    crossoverProperComplexRowPath_terminalProjection (crossoverShearRowPrefixMatrix E) hS.posSemidef hQ
  refine ⟨hPin,?_,?_,hFrozen.2.2.2.1⟩
  · simpa only [crossoverShearRowPrefixMatrix_one] using hIndependent
  · simpa only [crossoverShearRowPrefixMatrix_one] using hProjection

end NHBandPoisson
