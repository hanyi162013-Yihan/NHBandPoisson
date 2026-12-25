module

public import NHBandPoisson.CrossoverGaussianRowPathProjection
public import NHBandPoisson.GaussianConstraintGraphDensity
public import NHBandPoisson.GaussianProperComplexCovarianceBound

/-! Terminal projection of a path with a proper complex Gaussian driver
agrees with the complex regression in the closing constraint. -/

@[expose] public noncomputable section

open Matrix ProbabilityTheory MeasureTheory
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

local notation "E[" i "]" => EuclideanSpace ℝ (i×Fin 2)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem continuous_gaussianComplexMatrixRealification :
    Continuous (gaussianComplexMatrixRealification : Matrix J I ℂ→Matrix (J×Fin 2) (I×Fin 2) ℝ) := by
  apply continuous_matrix
  intro i j
  have h : Continuous (fun A : Matrix J I ℂ ↦ A i.1 j.1) := by fun_prop
  simp only [gaussianComplexMatrixRealification]
  split_ifs <;> fun_prop

def crossoverProperComplexRealMatrixPath (A : C(unitInterval,Matrix J I ℂ)) :
    C(unitInterval,Matrix (J×Fin 2) (I×Fin 2) ℝ) :=
  ⟨fun t ↦ gaussianComplexMatrixRealification (A t),
    continuous_gaussianComplexMatrixRealification.comp A.continuous⟩

theorem gaussianProperComplexRealRegression_eq_realification (S : Matrix I I ℂ)
    (B : Matrix J I ℂ) (hEnd : (gaussianConstraintCovariance S B).PosDef) :
    let T := gaussianProperComplexRealCovariance S
    let R := gaussianComplexMatrixRealification B
    let Q := R*T*Rᵀ
    (1:Matrix (I×Fin 2) (I×Fin 2) ℝ)-T*Rᵀ*Q⁻¹*R =
      gaussianComplexMatrixRealification (gaussianConstraintResidual S B) := by
  intro T R Q
  have hQ : Q=gaussianProperComplexRealCovariance (gaussianConstraintCovariance S B) :=
    gaussianProperComplexRealCovariance_readout S B B
  rw [hQ,inv_gaussianProperComplexRealCovariance hEnd]
  unfold T R gaussianProperComplexRealCovariance gaussianConstraintResidual gaussianConstraintRegression
  rw [← gaussianComplexMatrixRealification_conjTranspose,
    gaussianComplexMatrixRealification_sub,gaussianComplexMatrixRealification_one]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,gaussianComplexMatrixRealification_mul]
  norm_num

set_option maxHeartbeats 7500000 in
theorem crossoverProperComplexRowPath_terminalProjection
    (A : C(unitInterval,Matrix J I ℂ)) {S : Matrix I I ℂ} (hS : S.PosSemidef)
    (hEnd : (gaussianConstraintCovariance S (A 1)).PosDef) :
    let R := crossoverProperComplexRealMatrixPath A
    let T := gaussianProperComplexRealCovariance S
    let U := crossoverGaussianRowDriverPath R
    let B := gaussianComplexMatrixRealification (A 1)
    let P := gaussianComplexMatrixRealification (gaussianConstraintResidual S (A 1))
    let K := crossoverMatrixRowEndpointCrossMoment (crossoverGaussianRowDriverLaw R T)
    let F (x : E[I]) := crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient K) (U x)
    (∀ x,F x=U (gaussianMatrixReadout P x)) ∧
      (∀ x,F x 1=0) ∧ IndepFun F (gaussianMatrixReadout B) (gaussianProperComplex S) ∧
      (gaussianProperComplex S).map F=
        (gaussianProperComplex ((gaussianConstraintResidual S (A 1))*S*
          (gaussianConstraintResidual S (A 1))ᴴ)).map U := by
  intro R T U B P K F
  have hT : T.PosSemidef := posSemidef_gaussianProperComplexRealCovariance hS
  have hQ : R 1*T*(R 1)ᵀ=gaussianProperComplexRealCovariance (gaussianConstraintCovariance S (A 1)) :=
    gaussianProperComplexRealCovariance_readout S (A 1) (A 1)
  have hQD : IsUnit (R 1*T*(R 1)ᵀ).det := by
    rw [hQ]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (posDef_gaussianProperComplexRealCovariance hEnd).isUnit
  have hPoint (x : E[I]) : F x=U (gaussianMatrixReadout P x) := by
    have hF := crossoverMatrixTerminalRegressionPath_gaussianDriver R hT x
    dsimp only at hF
    change F x=U (gaussianMatrixReadout P x)
    change F x=U (gaussianMatrixReadout
      (1-T*Bᵀ*(B*T*Bᵀ)⁻¹*B) x) at hF
    rw [gaussianProperComplexRealRegression_eq_realification S (A 1) hEnd] at hF
    exact hF
  have hPinned := crossoverGaussianRow_terminalProjection_pinned_independent R hT hQD
  refine ⟨hPoint,hPinned.1,hPinned.2,?_⟩
  rw [show F=U ∘ gaussianMatrixReadout P from funext hPoint,
    ← Measure.map_map U.continuous.measurable (gaussianMatrixReadout P).continuous.measurable,
    gaussianProperComplex_map_matrix hS]

end NHBandPoisson
