module

public import NHBandPoisson.ExteriorBilinearActionLinear
public import NHBandPoisson.IndependentGaussianNilpotentAction
public import Mathlib.Algebra.Algebra.RestrictScalars

/-! A determinant moment of an affine Gaussian matrix depends on its exterior contractions. -/

@[expose] public noncomputable section

open Matrix ExteriorAlgebra MeasureTheory Module
open scoped NNReal ComplexConjugate BigOperators

namespace NHBandPoisson

abbrev ExteriorDeterminantVariables (m : ℕ) := Fin (m+m) → ℂ

def exteriorDeterminantMatrixAction (m : ℕ) :
    Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] ExteriorAlgebra ℂ (ExteriorDeterminantVariables m) :=
  exteriorBilinearActionLinear
    (fun i ↦ Pi.basisFun ℂ (Fin (m+m)) (Fin.castAdd m i))
    (fun j ↦ Pi.basisFun ℂ (Fin (m+m)) (Fin.natAdd m j))

def gaussianAffineMatrix {I : Type*} [Fintype I] {m : ℕ} (D : Matrix (Fin m) (Fin m) ℂ)
    (B C : I → Matrix (Fin m) (Fin m) ℂ) (z : I → ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  D + ∑ i, (z i • B i + conj (z i) • C i)

def gaussianDeterminantContraction {I : Type*} [Fintype I] {m : ℕ} (σ : I → ℝ≥0)
    (B C : I → Matrix (Fin m) (Fin m) ℂ) :
    ExteriorAlgebra ℂ (ExteriorDeterminantVariables m) :=
  ∑ i, (2*(σ i:ℝ):ℂ) • (exteriorDeterminantMatrixAction m (B i) * exteriorDeterminantMatrixAction m (C i))

/-- Scalar determinant expectation is invariant under replacements that preserve the
sum of the exterior Gaussian contractions. -/
theorem integral_gaussianAffineMatrix_det_eq_of_equal_contractions {m n n' : ℕ}
    (D : Matrix (Fin m) (Fin m) ℂ) (σ : Fin n → ℝ≥0) (σ' : Fin n' → ℝ≥0)
    (B C : Fin n → Matrix (Fin m) (Fin m) ℂ)
    (B' C' : Fin n' → Matrix (Fin m) (Fin m) ℂ)
    (h : gaussianDeterminantContraction σ B C = gaussianDeterminantContraction σ' B' C') :
    (∫ z, (gaussianAffineMatrix D B C z).det ∂Measure.pi (fun i ↦ circularGaussian (σ i))) =
      ∫ z, (gaussianAffineMatrix D B' C' z).det ∂Measure.pi (fun i ↦ circularGaussian (σ' i)) := by
  let V := ExteriorDeterminantVariables m
  let E := ExteriorAlgebra ℂ V
  let _ : Module ℚ E := Module.restrictScalars ℚ ℂ E
  let _ : IsScalarTower ℚ ℂ E := IsScalarTower.restrictScalars ℚ ℂ E
  let b := Pi.basisFun ℂ (Fin (m+m))
  let ℓ : E →ₗ[ℂ] ℂ := exteriorDeterminantReadout b
  let Φ := exteriorDeterminantMatrixAction m
  have hComm (S T : Matrix (Fin m) (Fin m) ℂ) : Commute (Φ S) (Φ T) :=
    exteriorBilinearActionLinear_commute _ _ S T
  have hNil (S : Matrix (Fin m) (Fin m) ℂ) : (Φ S)^(m+1) = 0 :=
    (exteriorBilinearAction_top_pow S _ _).2
  have hDet (S : Matrix (Fin m) (Fin m) ℂ) : ℓ (IsNilpotent.exp (Φ S)) = S.det := by
    rw [← finiteAlgebraExponential_eq_nilpotentExp m _ (hNil S)]
    exact exteriorDeterminantReadout_finiteAlgebraExponential b S
  have hAll (q : ℕ) (τ : Fin q → ℝ≥0) (F G : Fin q → Matrix (Fin m) (Fin m) ℂ) :
      (∫ z, (gaussianAffineMatrix D F G z).det ∂Measure.pi (fun i ↦ circularGaussian (τ i))) =
        ℓ (IsNilpotent.exp (Φ D + gaussianDeterminantContraction τ F G)) := by
    simp_rw [← hDet]
    have hAffine (z : Fin q → ℂ) :
        Φ (gaussianAffineMatrix D F G z) = Φ D + ∑ i, (z i • Φ (F i) + conj (z i) • Φ (G i)) := by
      unfold gaussianAffineMatrix
      simp only [map_add,map_sum,map_smul]
    simp_rw [hAffine]
    exact integral_independentCircularGaussian_nilpotentExp m τ (Φ D) ⟨m+1,hNil D⟩
      (fun i ↦ Φ (F i)) (fun i ↦ Φ (G i)) (fun i ↦ hNil (F i)) (fun i ↦ hNil (G i))
      (fun i j ↦ hComm _ _) (fun i j ↦ hComm _ _) (fun i j ↦ hComm _ _)
      (fun i ↦ hComm _ _) (fun i ↦ hComm _ _) ℓ
  rw [hAll n σ B C,hAll n' σ' B' C',h]

end NHBandPoisson
