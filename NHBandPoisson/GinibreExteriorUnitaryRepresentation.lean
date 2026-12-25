module

public import NHBandPoisson.ComplexUnitaryHaar
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The exterior power in the subset basis is a continuous unitary
representation. Its trace gives the signed characteristic coefficients. -/

@[expose] public noncomputable section

open Matrix Set Module
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "K" r => Set.powersetCard F r

def ginibreExteriorMatrix (r : ℕ) (A : M) : Matrix (K r) (K r) ℂ :=
  let B := (Pi.basisFun ℂ F).exteriorPower r
  LinearMap.toMatrix B B (exteriorPower.map r A.toLin')

theorem ginibreExteriorMatrix_apply (r : ℕ) (A : M) (s t : K r) :
    ginibreExteriorMatrix r A s t =
      (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
        (Set.powersetCard.ofFinEmbEquiv.symm t)).det := by
  unfold ginibreExteriorMatrix
  rw [LinearMap.toMatrix_apply,exteriorPower.basis_apply,exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti,exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.transpose_apply,Matrix.of_apply,Function.comp_apply,Basis.coord_apply,
    Pi.basisFun_repr,Pi.basisFun_apply,Matrix.toLin'_apply,Matrix.mulVec_single_one,Matrix.submatrix_apply]
  rfl

theorem ginibreExteriorMatrix_one (r : ℕ) : ginibreExteriorMatrix (k:=k) r (1:M)=1 := by
  unfold ginibreExteriorMatrix
  rw [Matrix.toLin'_one,exteriorPower.map_id,LinearMap.toMatrix_id]

theorem ginibreExteriorMatrix_mul (r : ℕ) (A B : M) :
    ginibreExteriorMatrix r (A*B)=ginibreExteriorMatrix r A*ginibreExteriorMatrix r B := by
  let b := (Pi.basisFun ℂ F).exteriorPower r
  change LinearMap.toMatrix b b (exteriorPower.map r (A*B).toLin') =
    LinearMap.toMatrix b b (exteriorPower.map r A.toLin') *
      LinearMap.toMatrix b b (exteriorPower.map r B.toLin')
  rw [Matrix.toLin'_mul,exteriorPower.map_comp,LinearMap.toMatrix_comp b b b]

theorem ginibreExteriorMatrix_conjTranspose (r : ℕ) (A : M) :
    ginibreExteriorMatrix r Aᴴ=(ginibreExteriorMatrix r A)ᴴ := by
  ext s t
  rw [Matrix.conjTranspose_apply,ginibreExteriorMatrix_apply,ginibreExteriorMatrix_apply,← Matrix.det_conjTranspose]
  rfl

theorem continuous_ginibreExteriorMatrix (r : ℕ) :
    Continuous (ginibreExteriorMatrix (k:=k) r) := by
  apply continuous_matrix
  intro s t
  simp_rw [ginibreExteriorMatrix_apply]
  exact (continuous_id.matrix_submatrix _ _).matrix_det

def ginibreExteriorRepresentation (r : ℕ) : U →* ComplexUnitary (K r) where
  toFun u := ⟨ginibreExteriorMatrix r u.val,Matrix.mem_unitaryGroup_iff'.mpr (by
    change (ginibreExteriorMatrix r u.val)ᴴ*ginibreExteriorMatrix r u.val=1
    rw [← ginibreExteriorMatrix_conjTranspose,← ginibreExteriorMatrix_mul,
      complexUnitary_conjTranspose_mul,ginibreExteriorMatrix_one])⟩
  map_one' := Subtype.ext (ginibreExteriorMatrix_one r)
  map_mul' u v := Subtype.ext (ginibreExteriorMatrix_mul r u.val v.val)

theorem continuous_ginibreExteriorRepresentation (r : ℕ) :
    Continuous (ginibreExteriorRepresentation (k:=k) r) :=
  ((continuous_ginibreExteriorMatrix r).comp continuous_subtype_val).subtype_mk _

theorem charpoly_coeff_eq_ginibreExteriorTrace (r : ℕ) (hr : r≤k) (A : M) :
    A.charpoly.coeff (k-r)=(-1)^r*(ginibreExteriorMatrix r A).trace := by
  have h := Matrix.charpoly_coeff_eq_sum_minors A r (by simpa using hr)
  simp only [Fintype.card_fin] at h
  rw [h]
  congr 1
  let f (s : Finset F) := (A.submatrix (Subtype.val : s → F) (Subtype.val : s → F)).det
  have hS : (∑ s ∈ Finset.univ.powersetCard r, f s) = ∑ s : K r, f s.val :=
    Finset.sum_subtype (Finset.univ.powersetCard r) (fun s : Finset F ↦ by simp) f
  change (∑ s ∈ Finset.univ.powersetCard r, f s) = _
  rw [Matrix.trace,hS]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.diag_apply,ginibreExteriorMatrix_apply]
  let e : Fin r ≃ s.val := (Set.powersetCard.orderIsoOfFin s).toEquiv
  exact (Matrix.det_submatrix_equiv_self e
    (A.submatrix (Subtype.val : s.val → F) (Subtype.val : s.val → F))).symm

end NHBandPoisson
