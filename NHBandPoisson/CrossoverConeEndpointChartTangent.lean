module

public import NHBandPoisson.CrossoverFreeCholeskyTangentCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Differentiating the Cholesky chart at the identity sends the
triangular coordinate tangent to its Hermitian symmetrization. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

def crossoverCholeskyEndpointTangent : (k : ℕ)→Y[k]→M[k+1]
  | 0 => fun p _ _ ↦ (p:ℂ)
  | k+1 => fun p ↦
    let e : Fin (k+1)⊕Fin 1≃Fin (k+2) := finSumFinEquiv
    (Matrix.fromBlocks (crossoverCholeskyEndpointTangent k p.1) 0
      (Matrix.replicateRow (Fin 1) (crossoverConjugateShearReadout p.2.2))
      ((p.2.1:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ))).submatrix e.symm e.symm

theorem crossoverCholeskyEndpointScale_zero (k : ℕ) (p : Y[k]) :
    crossoverCholeskyEndpointScale 0 k p=crossoverCholeskyEndpointZero k := by
  induction k with
  | zero => exact zero_mul p
  | succ k ih =>
    change (crossoverCholeskyEndpointScale 0 k p.1,(0*p.2.1,(0:ℝ) • p.2.2))=
      (crossoverCholeskyEndpointZero k,((0:ℝ),(0:E[k+1])))
    rw [ih,zero_mul,zero_smul]

theorem crossoverConjugateShearReadout_scaled {k : ℕ} (s : ℝ) (z : E[k]) :
    crossoverConjugateShearReadout (s • z)=(s:ℂ) • crossoverConjugateShearReadout z := by
  funext i
  apply Complex.ext <;> simp [crossoverConjugateShearReadout,PiLp.smul_apply,Complex.mul_re,Complex.mul_im]

theorem hasDerivAt_crossoverCholeskyStateFromEndpoints_scaled (k : ℕ) (p : Y[k]) :
    HasDerivAt (fun s : ℝ ↦ (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p)).2)
      (crossoverCholeskyEndpointTangent k p) 0 := by
  induction k with
  | zero =>
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    change HasDerivAt (fun s : ℝ ↦ (Real.exp (s*p):ℂ)) (p:ℂ) 0
    simpa only [id_eq,zero_mul,Real.exp_zero,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const p).exp.ofReal_comp)
  | succ k ih =>
    let j := k+1
    let A (s : ℝ) := (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p.1)).2
    let A' := crossoverCholeskyEndpointTangent k p.1
    let u := crossoverConjugateShearReadout p.2.2
    let B (s : ℝ) := crossoverTriangularRowMatrix j (A s,s*p.2.1,crossoverConjugateShearReadout (s • p.2.2))
    let B' := Matrix.fromBlocks A' 0 (Matrix.replicateRow (Fin 1) u)
      ((p.2.1:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ))
    let e : Fin j⊕Fin 1≃Fin (j+1) := finSumFinEquiv
    have hA : HasDerivAt A A' 0 := ih p.1
    have hA₀ : A 0=(1:M[j]) := by
      unfold A
      rw [crossoverCholeskyEndpointScale_zero,crossoverCholeskyStateFromEndpoints_zero]
    change HasDerivAt (fun s : ℝ ↦ (B s).submatrix e.symm e.symm) (B'.submatrix e.symm e.symm) 0
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    change HasDerivAt (fun s : ℝ ↦ B s (e.symm a) (e.symm b)) (B' (e.symm a) (e.symm b)) 0
    rcases e.symm a with a | a <;> rcases e.symm b with b | b
    · exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hA a) b
    · exact hasDerivAt_const 0 (0:ℂ)
    · change HasDerivAt (fun s : ℝ ↦ (crossoverConjugateShearReadout (s • p.2.2) ᵥ* A s) b) (u b) 0
      have hRow : HasDerivAt (fun s : ℝ ↦ (u ᵥ* A s) b) ((u ᵥ* A') b) 0 := by
        simp only [Matrix.vecMul,dotProduct]
        apply HasDerivAt.fun_sum
        intro i _
        exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) b).const_mul (u i)
      simp_rw [crossoverConjugateShearReadout_scaled,Matrix.smul_vecMul,Pi.smul_apply,smul_eq_mul]
      simpa only [hA₀,Matrix.vecMul_one,id_eq,Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,add_zero,u] using
        (((hasDerivAt_id (0:ℝ)).ofReal_comp).fun_mul hRow)
    · have h : a=b := Subsingleton.elim _ _
      subst b
      simp only [B,B',crossoverTriangularRowMatrix,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,
        Matrix.one_apply_eq,smul_eq_mul,mul_one]
      simpa only [id_eq,zero_mul,Real.exp_zero,one_mul] using
        (((hasDerivAt_id (0:ℝ)).mul_const p.2.1).exp.ofReal_comp)

theorem hasDerivAt_crossoverConeEndpointChart_scaled (k : ℕ) (p : Y[k]) :
    HasDerivAt (fun s : ℝ ↦ crossoverConeFromCholeskyTerminalState (k+1)
      (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p)))
      (crossoverCholeskyEndpointTangent k p+(crossoverCholeskyEndpointTangent k p)ᴴ) 0 := by
  let A (s : ℝ) := (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p)).2
  let D := crossoverCholeskyEndpointTangent k p
  have hA : HasDerivAt A D 0 := hasDerivAt_crossoverCholeskyStateFromEndpoints_scaled k p
  have hzero : A 0=(1:M[k+1]) := by
    unfold A
    rw [crossoverCholeskyEndpointScale_zero,crossoverCholeskyStateFromEndpoints_zero]
  have hEq (s : ℝ) : crossoverConeFromCholeskyTerminalState (k+1)
      (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p))=A s*(A s)ᴴ :=
    crossoverConeFromCholeskyStateFromEndpoints_eq_gram k (crossoverCholeskyEndpointScale s k p)
  simp_rw [hEq]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h : HasDerivAt (fun s : ℝ ↦ (A s*(A s)ᴴ) i j) ((D*(A 0)ᴴ+A 0*Dᴴ) i j) 0 := by
    simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.conjTranspose_apply,← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro l _
    have h₁ := hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) l
    have h₂ := hasDerivAt_pi.mp (hasDerivAt_pi.mp hA j) l
    have hC : HasDerivAt (fun s ↦ star (A s j l)) (star (D j l)) 0 := by
      simpa only [Function.comp_def,starRingEnd_apply,star_trivial] using h₂.star_conj
    exact h₁.mul hC
  simpa only [hzero,Matrix.conjTranspose_one,Matrix.mul_one,Matrix.one_mul] using h

end NHBandPoisson
