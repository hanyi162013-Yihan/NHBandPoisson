module

public import NHBandPoisson.CrossoverConeEndpointChart

/-! Every positive Hermitian matrix has a sequential endpoint
coordinate, obtained by solving the lower triangular factor by rows. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

private theorem surjective_crossoverConjugateShearReadout (k : ℕ) :
    Function.Surjective (crossoverConjugateShearReadout (k:=k)) := by
  intro u
  let z : E[k] := WithLp.toLp 2 (fun a : Fin k×Fin 2 ↦ if a.2=0 then (u a.1).re else -(u a.1).im)
  refine ⟨z,?_⟩
  funext i
  apply Complex.ext
  · simp [crossoverConjugateShearReadout,z]
  · simp [crossoverConjugateShearReadout,z]

theorem exists_crossoverCholeskyStateFromEndpoints_of_lower {k : ℕ} (A : M[k+1])
    (hA : A.IsLowerTriangular) (hD : ∀ i,0<A i i) :
    ∃ p : Y[k],crossoverCholeskyStateFromEndpoints k p=(fun i ↦ Real.log (A i i).re,A) := by
  induction k with
  | zero =>
    refine ⟨Real.log (A 0 0).re,Prod.ext ?_ ?_⟩
    · ext i
      fin_cases i
      rfl
    · ext i j
      fin_cases i
      fin_cases j
      change (Real.exp (Real.log (A 0 0).re):ℂ)=A 0 0
      obtain ⟨hRe,hIm⟩ := Complex.pos_iff.mp (hD 0)
      rw [Real.exp_log hRe]
      exact Complex.ext rfl hIm
  | succ k ih =>
    let j := k+1
    let B : M[j] := A.submatrix Fin.castSucc Fin.castSucc
    have hLower : B.IsLowerTriangular := fun a b h ↦ hA (show a.castSucc<b.castSucc from h)
    obtain ⟨p,hp⟩ := ih B hLower (fun i ↦ hD i.castSucc)
    let r (i : Fin j) := A (Fin.last j) i.castSucc
    let y := Real.log (A (Fin.last j) (Fin.last j)).re
    have hUnit : IsUnit B.det := by
      apply isUnit_iff_ne_zero.mpr
      rw [Matrix.det_of_isLowerTriangular _ hLower]
      exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ (hD a.castSucc).ne'
    obtain ⟨z,hz⟩ := surjective_crossoverConjugateShearReadout j (r ᵥ* B⁻¹)
    have hRow : crossoverConjugateShearReadout z ᵥ* B=r := by
      rw [hz,Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hUnit,Matrix.vecMul_one]
    have hLast : (Real.exp y:ℂ)=A (Fin.last j) (Fin.last j) := by
      obtain ⟨hRe,hIm⟩ := Complex.pos_iff.mp (hD (Fin.last j))
      change (Real.exp (Real.log (A (Fin.last j) (Fin.last j)).re):ℂ)=_
      rw [Real.exp_log hRe]
      exact Complex.ext rfl hIm
    refine ⟨(p,y,z),?_⟩
    change crossoverCholeskyTerminalStateExtend j (crossoverCholeskyStateFromEndpoints k p) y z=_
    rw [hp]
    refine Prod.ext ?_ ?_
    · funext i
      induction i using Fin.lastCases with
      | last => simp [crossoverCholeskyTerminalStateExtend,y]
      | cast i => simp [crossoverCholeskyTerminalStateExtend,B,Matrix.submatrix_apply]
    · ext a b
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last =>
          simpa only [crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
            finSumFinEquiv_symm_last,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.one_apply_eq,
            smul_eq_mul,mul_one] using hLast
        | cast b =>
          simpa [crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
            finSumFinEquiv_symm_apply_castSucc,finSumFinEquiv_symm_last,r] using congrFun hRow b
      | cast a =>
        induction b using Fin.lastCases with
        | last =>
          simp only [crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,Matrix.submatrix_apply,
            finSumFinEquiv_symm_apply_castSucc,finSumFinEquiv_symm_last,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply]
          exact (hA (Fin.castSucc_lt_last a)).symm
        | cast b =>
          simp [crossoverCholeskyTerminalStateExtend,crossoverTriangularRowMatrix,B,Matrix.submatrix_apply,
            finSumFinEquiv_symm_apply_castSucc]

theorem exists_crossoverConeFromCholeskyEndpoints_of_posDef {k : ℕ} (P : M[k+1]) (hP : P.PosDef) :
    ∃ p : Y[k],crossoverConeFromCholeskyTerminalState (k+1) (crossoverCholeskyStateFromEndpoints k p)=P := by
  obtain ⟨T,hT,_⟩ := existsUnique_complexCholeskyFactor P hP
  let A := Tᴴ
  have hL : A.IsLowerTriangular := fun i j h ↦ star_eq_zero.mpr (hT.1 h)
  have hD (i : Fin (k+1)) : 0<A i i := by
    obtain ⟨hRe,hIm⟩ := Complex.pos_iff.mp (hT.2.1 i)
    apply Complex.pos_iff.mpr
    refine ⟨hRe,?_⟩
    change 0 = -(T i i).im
    rw [← hIm,neg_zero]
  obtain ⟨p,hp⟩ := exists_crossoverCholeskyStateFromEndpoints_of_lower A hL hD
  refine ⟨p,?_⟩
  rw [hp]
  let x : X[k+1] := (ContinuousMap.const unitInterval (fun i ↦ Real.log (A i i).re),
    ContinuousMap.const unitInterval (fun i j ↦ A i j))
  change crossoverPositiveShearPathWeight (k+1) (x,1)*
    (crossoverPositiveShearPathWeight (k+1) (x,1))ᴴ=P
  have hEq : crossoverPositiveShearPathWeight (k+1) (x,1)=A := by
    ext i j
    unfold crossoverPositiveShearPathWeight
    split_ifs with hlt heq
    · exact (hL hlt).symm
    · subst j
      obtain ⟨hRe,hIm⟩ := Complex.pos_iff.mp (hD i)
      change (Real.exp (Real.log (A i i).re):ℂ)=_
      rw [Real.exp_log hRe]
      exact Complex.ext rfl hIm
    · rfl
  rw [hEq]
  simpa only [A,Matrix.conjTranspose_conjTranspose] using hT.2.2

end NHBandPoisson
