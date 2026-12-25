module

public import NHBandPoisson.CrossoverCompactFrobeniusCoordinates
public import NHBandPoisson.GinibreRealCongruenceDeterminant
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! In Frobenius coordinates, unitary conjugation of Hermitian
matrices is an orthogonal change of the real Gaussian variables. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin k)
local notation "R[" k "]" => (Fin k×Fin k→ℝ)

def crossoverCompactFrobeniusReadout (k : ℕ) : M[k] →L[ℝ] R[k] :=
  ((LinearMap.pi fun p : Fin k×Fin k ↦
    (crossoverCompactFrobeniusWeight p)⁻¹ • LinearMap.proj p).toContinuousLinearMap).comp
      (ginibreHermitianCoordinateReadout k)

private theorem crossoverCompactFrobeniusWeight_ne_zero {k : ℕ} (p : Fin k×Fin k) :
    crossoverCompactFrobeniusWeight p≠0 := by
  unfold crossoverCompactFrobeniusWeight
  split_ifs
  · norm_num
  · exact inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem crossoverCompactFrobeniusCoordinates_readout (k : ℕ) (X : M[k]) (hX : X.IsHermitian) :
    crossoverCompactFrobeniusCoordinates k (crossoverCompactFrobeniusReadout k X)=X := by
  have h : (fun p : Fin k×Fin k ↦ crossoverCompactFrobeniusWeight p*
      crossoverCompactFrobeniusReadout k X p)=ginibreHermitianCoordinateReadout k X := by
    funext p
    change crossoverCompactFrobeniusWeight p*((crossoverCompactFrobeniusWeight p)⁻¹*
      ginibreHermitianCoordinateReadout k X p)=_
    rw [← mul_assoc,mul_inv_cancel₀ (crossoverCompactFrobeniusWeight_ne_zero p),one_mul]
  rw [crossoverCompactFrobeniusCoordinates_apply,h,← ginibreHermitianCoordinateMap_apply]
  exact ginibreHermitianCoordinateMap_readout_of_isHermitian X hX

theorem ginibreHilbertSchmidtSq_unitary_conjugation {k : ℕ} (U : ComplexUnitary (Fin k)) (X : M[k]) :
    ginibreHilbertSchmidtSq (U.val*X*U.valᴴ)=ginibreHilbertSchmidtSq X := by
  have hU : U.valᴴ*U.val=1 := Unitary.star_mul_self_of_mem U.property
  have hGram : (U.val*X*U.valᴴ)ᴴ*(U.val*X*U.valᴴ)=U.val*(Xᴴ*X)*U.valᴴ := by
    calc
      _ = U.val*Xᴴ*(U.valᴴ*U.val)*X*U.valᴴ := by
        simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold ginibreHilbertSchmidtSq
  rw [hGram,Matrix.trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul]

def crossoverCompactConjugationLinearMap {k : ℕ} (U : ComplexUnitary (Fin k)) : E[k] →ₗ[ℝ] E[k] :=
  let conjugate : M[k] →ₗ[ℝ] M[k] :=
    { toFun := fun X ↦ U.val*X*U.valᴴ
      map_add' := by intro X Y; simp only [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intro r X; simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  let e : E[k] ≃ₗ[ℝ] R[k] := WithLp.linearEquiv 2 ℝ R[k]
  e.symm.toLinearMap.comp ((crossoverCompactFrobeniusReadout k).toLinearMap.comp
    (conjugate.comp ((crossoverCompactFrobeniusCoordinates k).toLinearMap.comp e.toLinearMap)))

theorem crossoverCompactConjugationLinearMap_readout {k : ℕ} (U : ComplexUnitary (Fin k)) (x : E[k]) :
    crossoverCompactFrobeniusCoordinates k (crossoverCompactConjugationLinearMap U x).ofLp=
      U.val*crossoverCompactFrobeniusCoordinates k x.ofLp*U.valᴴ := by
  let Y := crossoverCompactFrobeniusCoordinates k x.ofLp
  let X := U.val*Y*U.valᴴ
  have hY : Y.IsHermitian := isHermitian_crossoverCompactFrobeniusCoordinates x.ofLp
  have hX : X.IsHermitian := by
    change Xᴴ=X
    simp only [X,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hY.eq,Matrix.mul_assoc]
  exact crossoverCompactFrobeniusCoordinates_readout k X hX

set_option maxHeartbeats 9200000 in
def crossoverCompactConjugationIsometry {k : ℕ} (U : ComplexUnitary (Fin k)) : E[k]≃ₗᵢ[ℝ]E[k] := by
  let A := crossoverCompactConjugationLinearMap U
  have hA (x : E[k]) : ‖A x‖=‖x‖ := by
    have h : ‖A x‖^2=‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
        ← ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates,
        ← ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates,
        crossoverCompactConjugationLinearMap_readout,ginibreHilbertSchmidtSq_unitary_conjugation]
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)
  let L : E[k]→ₗᵢ[ℝ]E[k] := ⟨A,hA⟩
  exact LinearIsometryEquiv.ofSurjective L (LinearMap.injective_iff_surjective.mp L.injective)

theorem map_stdGaussian_crossoverCompactConjugation {k : ℕ} (U : ComplexUnitary (Fin k)) :
    (stdGaussian (E[k])).map (crossoverCompactConjugationIsometry U)=stdGaussian (E[k]) :=
  stdGaussian_map (crossoverCompactConjugationIsometry U)

end NHBandPoisson
