module

public import NHBandPoisson.CrossoverCompactFrobeniusConjugation
public import NHBandPoisson.GaussianIsotropicProduct

/-! Frobenius Gaussian matrix laws are invariant under unitary
conjugation at every scalar variance. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" k "]" => Fin k×Fin k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ J[k]
local notation "R[" k "]" => Matrix J[k] J[k] ℝ

set_option maxHeartbeats 8300000 in
theorem map_isotropicGaussian_crossoverCompactConjugation {k : ℕ}
    (v : ℝ≥0) (U : ComplexUnitary (Fin k)) :
    (multivariateGaussian (0:E[k]) ((v:ℝ) • (1:R[k]))).map
      (crossoverCompactConjugationIsometry U)=multivariateGaussian (0:E[k]) ((v:ℝ) • (1:R[k])) := by
  let a := Real.sqrt (v:ℝ)
  let A : R[k] := a • 1
  let S := rectangularEuclideanLinear A
  let V := crossoverCompactConjugationIsometry U
  let μ := multivariateGaussian (0:E[k]) ((v:ℝ) • (1:R[k]))
  have hA : A*Aᴴ=(v:ℝ) • (1:R[k]) := by
    unfold A
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_trivial,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,← sq,Real.sq_sqrt v.coe_nonneg]
  have hμ : (stdGaussian (E[k])).map S=μ := by
    rw [map_stdGaussian_rectangularEuclideanLinear,hA]
  have hS (x : E[k]) : S x=a • x := by
    ext i
    rw [show S x=(rectangularEuclideanLinear A) x from rfl,rectangularEuclideanLinear_apply]
    simp [A,Matrix.smul_mulVec]
  have hComm : (V:E[k]→E[k]) ∘ S=S ∘ (V:E[k]→E[k]) := by
    funext x
    simp only [Function.comp_apply,hS,map_smul]
  change μ.map V=μ
  rw [← hμ,Measure.map_map V.continuous.measurable S.continuous.measurable,hComm,
    ← Measure.map_map S.continuous.measurable V.continuous.measurable,
    map_stdGaussian_crossoverCompactConjugation]

def crossoverCompactHermitianGaussian (k : ℕ) (v : ℝ≥0) : Measure M[k] :=
  (Measure.pi (fun _ : J[k] ↦ gaussianReal 0 v)).map (crossoverCompactFrobeniusCoordinates k)

theorem continuous_crossoverCompactUnitaryConjugation {k : ℕ} (U : ComplexUnitary (Fin k)) :
    Continuous (fun X : M[k] ↦ U.val*X*U.valᴴ) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

set_option maxHeartbeats 7400000 in
theorem map_crossoverCompactHermitianGaussian_unitary {k : ℕ} (v : ℝ≥0)
    (U : ComplexUnitary (Fin k)) :
    (crossoverCompactHermitianGaussian k v).map (fun X ↦ U.val*X*U.valᴴ)=
      crossoverCompactHermitianGaussian k v := by
  let ν := multivariateGaussian (0:E[k]) ((v:ℝ) • (1:R[k]))
  let V := crossoverCompactConjugationIsometry U
  let R := crossoverCompactFrobeniusCoordinates k
  let e := MeasurableEquiv.toLp 2 (J[k]→ℝ)
  let F := (fun x : E[k] ↦ R x.ofLp)
  let g (X : M[k]) := U.val*X*U.valᴴ
  have hF : Measurable F := R.continuous.measurable.comp e.symm.measurable
  have hg : Measurable g := (continuous_crossoverCompactUnitaryConjugation U).measurable
  have hμ : crossoverCompactHermitianGaussian k v=ν.map F := by
    unfold crossoverCompactHermitianGaussian ν
    rw [multivariateGaussian_zero_isotropic_eq_pi,Measure.map_map hF e.measurable]
    rfl
  have hEq : g ∘ F=F ∘ (V:E[k]→E[k]) := by
    funext x
    exact (crossoverCompactConjugationLinearMap_readout U x).symm
  rw [hμ,Measure.map_map hg hF,hEq,← Measure.map_map hF V.continuous.measurable]
  exact congrArg (fun μ : Measure E[k] ↦ μ.map F) (map_isotropicGaussian_crossoverCompactConjugation v U)

end NHBandPoisson
