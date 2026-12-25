module

public import NHBandPoisson.GinibreRankOneUnitaryCircle
public import NHBandPoisson.GinibreUnitaryReindex
public import NHBandPoisson.GinibreBorderedDeterminantBound
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The direct sum, tensor product, and determinant powers of unitary
representations, together with their character identities. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {G I J : Type*} [Group G]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def ginibreUnitaryCharacter (ρ : G →* ComplexUnitary I) (g : G) : ℂ :=
  (ρ g).val.trace

theorem ginibreUnitaryCharacter_reindex (e : I ≃ J) (ρ : G →* ComplexUnitary I) :
    ginibreUnitaryCharacter ((ginibreUnitaryReindex e).toMonoidHom.comp ρ) =
      ginibreUnitaryCharacter ρ := by
  ext g
  change (∑ j : J, (ρ g).val (e.symm j) (e.symm j)) = ∑ i : I, (ρ g).val i i
  exact e.symm.sum_comp fun i ↦ (ρ g).val i i

def ginibreDirectSumMatrix (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    Matrix (I ⊕ J) (I ⊕ J) ℂ := Matrix.fromBlocks A 0 0 B

omit [DecidableEq I] [DecidableEq J] in
private theorem ginibreDirectSumMatrix_mul (A C : Matrix I I ℂ) (B D : Matrix J J ℂ) :
    ginibreDirectSumMatrix A B * ginibreDirectSumMatrix C D =
      ginibreDirectSumMatrix (A*C) (B*D) := by
  simp [ginibreDirectSumMatrix, Matrix.fromBlocks_multiply]

def ginibreUnitaryDirectSum (ρ : G →* ComplexUnitary I) (σ : G →* ComplexUnitary J) :
    G →* ComplexUnitary (I ⊕ J) where
  toFun g := ⟨ginibreDirectSumMatrix (ρ g).val (σ g).val, Matrix.mem_unitaryGroup_iff'.mpr (by
    change (ginibreDirectSumMatrix (ρ g).val (σ g).val)ᴴ * _ = _
    have h : (ginibreDirectSumMatrix (ρ g).val (σ g).val)ᴴ =
        ginibreDirectSumMatrix (ρ g).valᴴ (σ g).valᴴ := by
      simp only [ginibreDirectSumMatrix, Matrix.fromBlocks_conjTranspose,
        Matrix.conjTranspose_zero]
    rw [h, ginibreDirectSumMatrix_mul, complexUnitary_conjTranspose_mul,
      complexUnitary_conjTranspose_mul, ginibreDirectSumMatrix, Matrix.fromBlocks_one])⟩
  map_one' := by
    apply Subtype.ext
    simp only [map_one]
    exact Matrix.fromBlocks_one
  map_mul' g h := by
    apply Subtype.ext
    simp only [map_mul]
    exact (ginibreDirectSumMatrix_mul (ρ g).val (ρ h).val (σ g).val (σ h).val).symm

theorem ginibreUnitaryCharacter_directSum
    (ρ : G →* ComplexUnitary I) (σ : G →* ComplexUnitary J) :
    ginibreUnitaryCharacter (ginibreUnitaryDirectSum ρ σ) =
      ginibreUnitaryCharacter ρ + ginibreUnitaryCharacter σ := by
  ext g
  simp [ginibreUnitaryCharacter, ginibreUnitaryDirectSum, ginibreDirectSumMatrix,
    Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

def ginibreUnitaryTensor (ρ : G →* ComplexUnitary I) (σ : G →* ComplexUnitary J) :
    G →* ComplexUnitary (I × J) where
  toFun g := ⟨(ρ g).val ⊗ₖ (σ g).val, Matrix.mem_unitaryGroup_iff'.mpr (by
    change ((ρ g).val ⊗ₖ (σ g).val)ᴴ * _ = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      complexUnitary_conjTranspose_mul, complexUnitary_conjTranspose_mul,
      Matrix.one_kronecker_one])⟩
  map_one' := by
    apply Subtype.ext
    simp only [map_one]
    exact Matrix.one_kronecker_one
  map_mul' g h := by
    apply Subtype.ext
    simp only [map_mul]
    exact Matrix.mul_kronecker_mul _ _ _ _

theorem ginibreUnitaryCharacter_tensor
    (ρ : G →* ComplexUnitary I) (σ : G →* ComplexUnitary J) :
    ginibreUnitaryCharacter (ginibreUnitaryTensor ρ σ) =
      ginibreUnitaryCharacter ρ * ginibreUnitaryCharacter σ := by
  ext g
  exact Matrix.trace_kronecker _ _

section ContinuousRepresentations

variable [TopologicalSpace G]

theorem continuous_ginibreUnitaryDirectSum
    {ρ : G →* ComplexUnitary I} {σ : G →* ComplexUnitary J}
    (hρ : Continuous ρ) (hσ : Continuous σ) : Continuous (ginibreUnitaryDirectSum ρ σ) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have hR : Continuous (fun g : G ↦ (ρ g).val) := continuous_subtype_val.comp hρ
  have hS : Continuous (fun g : G ↦ (σ g).val) := continuous_subtype_val.comp hσ
  cases i <;> cases j
  · exact hR.matrix_elem _ _
  · exact continuous_const
  · exact continuous_const
  · exact hS.matrix_elem _ _

theorem continuous_ginibreUnitaryTensor
    {ρ : G →* ComplexUnitary I} {σ : G →* ComplexUnitary J}
    (hρ : Continuous ρ) (hσ : Continuous σ) : Continuous (ginibreUnitaryTensor ρ σ) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have hR : Continuous (fun g : G ↦ (ρ g).val) := continuous_subtype_val.comp hρ
  have hS : Continuous (fun g : G ↦ (σ g).val) := continuous_subtype_val.comp hσ
  exact (hR.matrix_elem i.1 j.1).mul (hS.matrix_elem i.2 j.2)

end ContinuousRepresentations

def ginibreUnitaryDeterminantCircle : ComplexUnitary I →* Circle where
  toFun u := ⟨u.val.det, mem_sphere_zero_iff_norm.mpr (norm_det_complexUnitary_eq_one u)⟩
  map_one' := Subtype.ext Matrix.det_one
  map_mul' u v := Subtype.ext (Matrix.det_mul u.val v.val)

def ginibreUnitaryDeterminantPower (m : ℤ) : ComplexUnitary I →* ComplexUnitary (Fin 1) :=
  ginibreRankOneUnitaryCircle.symm.toMonoidHom.comp
    ((zpowGroupHom m : Circle →* Circle).comp ginibreUnitaryDeterminantCircle)

theorem continuous_ginibreUnitaryDeterminantPower (m : ℤ) :
    Continuous (ginibreUnitaryDeterminantPower (I := I) m) :=
  continuous_ginibreRankOneUnitaryCircle_symm.comp
    ((continuous_subtype_val.matrix_det.subtype_mk
      (fun u : ComplexUnitary I ↦ mem_sphere_zero_iff_norm.mpr
        (norm_det_complexUnitary_eq_one u))).zpow m)

theorem ginibreUnitaryCharacter_determinantPower (m : ℤ) (u : ComplexUnitary I) :
    ginibreUnitaryCharacter (ginibreUnitaryDeterminantPower m) u = u.val.det^m := by
  change (∑ _ : Fin 1, ((ginibreUnitaryDeterminantCircle u)^m : Circle).val) = _
  rw [Fin.sum_univ_one, Circle.coe_zpow]
  rfl

end NHBandPoisson
