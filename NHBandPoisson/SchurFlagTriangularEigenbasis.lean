module

public import NHBandPoisson.SchurFlagFrameNormalization
public import NHBandPoisson.OrderedSchurBasis
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! The eigenvectors of a simple triangular matrix can be chosen in
the order of the diagonal and with the same nested coordinate spans. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {k : ℕ}

private def triangularPrefix (A : Matrix (Fin k) (Fin k) ℂ) (j : Fin k) :
    Matrix (Fin (j.val+1)) (Fin (j.val+1)) ℂ :=
  A.submatrix (flagPrefixIndex j) (flagPrefixIndex j)

private def extendFlagPrefix (j : Fin k) (v : Fin (j.val+1) → ℂ) (i : Fin k) : ℂ :=
  if hi : i ≤ j then v ⟨i.val,Nat.lt_succ_of_le hi⟩ else 0

private theorem extendFlagPrefix_apply_prefix (j : Fin k) (v : Fin (j.val+1) → ℂ)
    (i : Fin (j.val+1)) : extendFlagPrefix j v (flagPrefixIndex j i) = v i :=
  dite_eq_left (Nat.le_of_lt_succ i.isLt)

private theorem exists_triangularPrefixEigenvector
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (j : Fin k) :
    ∃ v : Fin (j.val+1) → ℂ, v ≠ 0 ∧ triangularPrefix A j *ᵥ v = A j j • v := by
  let B := triangularPrefix A j
  have hB : B.IsUpperTriangular := by
    intro i l h
    exact hA (show flagPrefixIndex j l < flagPrefixIndex j i from h)
  have hEig : Module.End.HasEigenvalue B.toLin' (A j j) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin',
      Matrix.charpoly_of_isUpperTriangular B hB]
    change _ = 0
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last j.val))
    simp [B,triangularPrefix]
  obtain ⟨v,hv⟩ := hEig.exists_hasEigenvector
  exact ⟨v,hv.2,hv.apply_eq_smul⟩

private theorem mulVec_extendFlagPrefix
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular)
    (j : Fin k) (v : Fin (j.val+1) → ℂ) :
    A *ᵥ extendFlagPrefix j v = extendFlagPrefix j (triangularPrefix A j *ᵥ v) := by
  funext i
  change (∑ l, A i l * extendFlagPrefix j v l) = _
  rw [sum_eq_sum_embedding_of_zero_outside (flagPrefixIndex j) _ (fun l hl ↦ by
    have h := mt mem_range_flagPrefixIndex_iff.mpr hl
    rw [extendFlagPrefix,dite_eq_right h,mul_zero])]
  simp only [extendFlagPrefix_apply_prefix]
  by_cases hi : i ≤ j
  · obtain ⟨a,rfl⟩ := mem_range_flagPrefixIndex_iff.mpr hi
    rw [extendFlagPrefix_apply_prefix]
    rfl
  · rw [extendFlagPrefix,dite_eq_right hi]
    apply Finset.sum_eq_zero
    intro l _
    have hl : flagPrefixIndex j l ≤ j := Nat.le_of_lt_succ l.isLt
    rw [hA (hl.trans_lt (lt_of_not_ge hi)),zero_mul]

/-- A simple upper-triangular matrix has an invertible upper-triangular
eigenbasis ordered by its diagonal. -/
theorem exists_flagUpperTriangularEigenbasis
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular)
    (hdiag : Function.Injective (fun j ↦ A j j)) :
    ∃ T : Matrix (Fin k) (Fin k) ℂ, T.IsUpperTriangular ∧ T.det ≠ 0 ∧
      A * T = T * Matrix.diagonal (fun j ↦ A j j) := by
  choose v hv hAv using exists_triangularPrefixEigenvector A hA
  let w (j : Fin k) := extendFlagPrefix j (v j)
  have hw (j : Fin k) : w j ≠ 0 := by
    intro h
    apply hv j
    funext i
    exact (extendFlagPrefix_apply_prefix j (v j) i).symm.trans (congrFun h (flagPrefixIndex j i))
  have hAw (j : Fin k) : A *ᵥ w j = A j j • w j := by
    change A *ᵥ extendFlagPrefix j (v j) = A j j • extendFlagPrefix j (v j)
    rw [mulVec_extendFlagPrefix A hA j,hAv j]
    funext i
    by_cases hi : i ≤ j
    · simp only [extendFlagPrefix,dite_eq_left hi,Pi.smul_apply]
    · simp only [extendFlagPrefix,dite_eq_right hi,Pi.smul_apply,smul_zero]
  have hEig (j : Fin k) : Module.End.HasEigenvector A.toLin' (A j j) (w j) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (hAw j),hw j⟩
  let T : Matrix (Fin k) (Fin k) ℂ := .of fun i j ↦ w j i
  have hLI : LinearIndependent ℂ T.col :=
    Module.End.eigenvectors_linearIndependent' A.toLin' (fun j ↦ A j j) hdiag w hEig
  have hUnit : IsUnit T := Matrix.linearIndependent_col_iff_isUnit.mp hLI
  have hDet : T.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det T).mp hUnit)
  refine ⟨T,?_,hDet,?_⟩
  · intro i j h
    exact dite_eq_right (not_le_of_gt h)
  · ext i j
    rw [Matrix.mul_diagonal]
    change (A *ᵥ w j) i = w j i * A j j
    rw [hAw j]
    exact mul_comm _ _

theorem exists_smul_eq_of_simple_matrix_eigenvectors
    {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix J J ℂ) (hSimple : X.charpoly.Separable)
    (z : ℂ) (v w : J → ℂ) (hv : v ≠ 0)
    (hV : X *ᵥ v = z • v) (hW : X *ᵥ w = z • w) :
    ∃ c : ℂ, c • v = w := by
  let E := Module.End.eigenspace X.toLin' z
  have hv' : v ∈ E := Module.End.mem_eigenspace_iff.mpr hV
  have hw' : w ∈ E := Module.End.mem_eigenspace_iff.mpr hW
  have hdim : Module.finrank ℂ E ≤ 1 := by
    have h := LinearMap.finrank_eigenspace_le X.toLin' z
    rw [Matrix.charpoly_toLin'] at h
    exact h.trans (Polynomial.rootMultiplicity_le_one_of_separable hSimple z)
  have hle : (ℂ ∙ v) ≤ E := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv')
  have he : (ℂ ∙ v) = E :=
    Submodule.eq_of_le_of_finrank_le hle (by rwa [finrank_span_singleton hv])
  rw [← he] at hw'
  exact Submodule.mem_span_singleton.mp hw'

end NHBandPoisson
