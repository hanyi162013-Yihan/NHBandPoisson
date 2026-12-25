module

public import NHBandPoisson.OrderedSchurBasis
public import NHBandPoisson.GinibreUnitarySpectralJacobian

/-! A unitary matrix with simple spectrum is conjugate to an ordered
diagonal matrix. Its orthonormal eigenbases differ by permutation and
individual unit complex factors. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem ginibreUnitary_eq_diagonal_of_upperTriangular (A : U)
    (hA : A.val.IsUpperTriangular) : A.val = Matrix.diagonal (fun i ↦ A.val i i) := by
  have hInv : A.val⁻¹ = A.valᴴ :=
    Matrix.inv_eq_left_inv (complexUnitary_conjTranspose_mul A)
  have hA' : A.valᴴ.IsUpperTriangular := hInv ▸ upperTriangular_nonsing_inv A.val hA
  ext i j
  by_cases h : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h]
    rcases lt_or_gt_of_ne h with h | h
    · exact star_eq_zero.mp (hA' h)
    · exact hA h

theorem ginibreUnitary_norm_diag_of_eq_diagonal (A : U) {z : Fin k → ℂ}
    (hA : A.val = Matrix.diagonal z) (i : Fin k) : ‖z i‖=1 := by
  have h := complexUnitary_conjTranspose_mul A
  rw [hA,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal] at h
  have hi := congrArg (fun B : M ↦ B i i) h
  rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq] at hi
  have hN := congrArg norm hi
  change ‖star (z i)*z i‖=‖(1:ℂ)‖ at hN
  rw [norm_mul,norm_star,norm_one] at hN
  nlinarith only [hN,norm_nonneg (z i)]

theorem ginibreUnitary_exists_orderedDiagonalization_of_simple (u : U) (hu : u.val.charpoly.Separable) :
    ∃ (V : U) (z : Fin k → ℂ), Function.Injective z ∧ (∀ i, ‖z i‖=1) ∧
      u.val=V.val*Matrix.diagonal z*V.valᴴ := by
  obtain ⟨V,B,hMul,hB,hEig⟩ := exists_ordered_unitary_schur_of_charpoly_separable u.val hu
  let A : U := V⁻¹*u*V
  have hA : A.val=B := by
    change (V.valᴴ*u.val)*V.val=B
    rw [Matrix.mul_assoc,hMul,← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.one_mul]
  let z (i : Fin k) := orderedEigenvalues u.val (Fin.cast (Fintype.card_fin k).symm i)
  have hDiag : B=Matrix.diagonal z := by
    rw [← hA,ginibreUnitary_eq_diagonal_of_upperTriangular A (hA.symm ▸ hB)]
    congr 1
    funext i
    rw [hA]
    exact hEig i
  refine ⟨V,z,(orderedEigenvalues_injective_of_separable hu).comp
    (Fin.cast_injective (Fintype.card_fin k).symm),ginibreUnitary_norm_diag_of_eq_diagonal A
      (hA.trans hDiag),?_⟩
  rw [← hDiag,← hMul,Matrix.mul_assoc,complexUnitary_mul_conjTranspose,Matrix.mul_one]

theorem ginibreUnitarySpectral_intertwiner_entry_zero {z w : Fin k → ℂ} {B : M}
    (h : Matrix.diagonal z*B=B*Matrix.diagonal w) {i j : Fin k} (hzw : z i≠w j) :
    B i j=0 := by
  have hij := congrArg (fun X : M ↦ X i j) h
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (B i j)] at hij
  exact (mul_eq_zero.mp (show (z i-w j)*B i j=0 by rw [sub_mul,hij,sub_self])).resolve_left
    (sub_ne_zero.mpr hzw)

theorem ginibreUnitarySpectral_commuting_diagonal {z : Fin k → ℂ} (hz : Function.Injective z)
    {B : M} (h : Matrix.diagonal z*B=B*Matrix.diagonal z) :
    B=Matrix.diagonal (fun i ↦ B i i) := by
  ext i j
  by_cases hij : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact ginibreUnitarySpectral_intertwiner_entry_zero h (fun h' ↦ hij (hz h'))

theorem ginibreUnitarySpectral_existsUnique_intertwiner_perm {z w : Fin k → ℂ}
    (hz : Function.Injective z) (hw : Function.Injective w) (B : U)
    (h : Matrix.diagonal z*B.val=B.val*Matrix.diagonal w) :
    ∃! σ : Equiv.Perm (Fin k), (∀ j, z (σ j)=w j) ∧
      (∀ i j, i≠σ j → B.val i j=0) := by
  classical
  have hCol (j : Fin k) : ∃ i, B.val i j≠0 := by
    by_contra! hZero
    have hh := congrArg (fun X : M ↦ X j j) (complexUnitary_conjTranspose_mul B)
    change (B.valᴴ*B.val) j j=(1:M) j j at hh
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,hZero,mul_zero,Finset.sum_const_zero,
      Matrix.one_apply_eq] at hh
    exact zero_ne_one hh
  choose f hf using hCol
  have hfEig (j : Fin k) : z (f j)=w j := by
    by_contra hne
    exact hf j (ginibreUnitarySpectral_intertwiner_entry_zero h hne)
  have hfInj : Function.Injective f := by
    intro i j he
    apply hw
    rw [← hfEig i,← hfEig j,he]
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfInj)
  refine ⟨σ,⟨hfEig,?_⟩,?_⟩
  · intro i j hij
    exact ginibreUnitarySpectral_intertwiner_entry_zero h (fun he ↦ hij (hz (he.trans (hfEig j).symm)))
  · intro τ hτ
    apply Equiv.ext
    intro j
    exact hz ((hτ.1 j).trans (hfEig j).symm)

end NHBandPoisson
