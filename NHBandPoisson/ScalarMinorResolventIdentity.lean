module

public import NHBandPoisson.ScalarDiagonalSchur

/-! The rank-one relation between a Green matrix and the Green matrix
after removing a scalar site. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem inv_entry_mul_eq_minor_difference (M : Matrix J J ℂ) (i : J)
    (j k : {a : J // a≠i}) (hM : M.det≠0) (hD : (scalarPrincipalMinor M i).det≠0) :
    M⁻¹ j.val i*M⁻¹ i k.val =
      M⁻¹ i i*(M⁻¹ j.val k.val-(scalarPrincipalMinor M i)⁻¹ j k) := by
  let e := scalarSiteSplit i
  let T := M.submatrix e e
  let D := scalarPrincipalMinor M i
  let B := scalarSchurRow M i
  let C := scalarSchurCol M i
  let A : Matrix Unit Unit ℂ := M.submatrix (fun _ : Unit ↦ i) (fun _ : Unit ↦ i)
  let H := (A-B*D⁻¹*C)⁻¹
  let R := B*D⁻¹
  let L := D⁻¹*C
  have hT : T.det≠0 := by unfold T; rwa [Matrix.det_submatrix_equiv_self]
  have hFrom : Matrix.fromBlocks A B C D=T := by
    ext u v
    rcases u with u | u <;> rcases v with v | v <;> rfl
  have hB : (Matrix.fromBlocks A B C D).det≠0 := hFrom ▸ hT
  have h := inv_fromBlocks₂₂_eq A B C D hD hB
  rw [hFrom,show T⁻¹=M⁻¹.submatrix e e from Matrix.inv_submatrix_equiv M e e] at h
  have h' : M⁻¹.submatrix e e=Matrix.fromBlocks H (-(H*R)) (-(L*H)) (D⁻¹+L*H*R) := by
    simpa only [H,R,L,Matrix.mul_assoc] using h
  have h00 := congrArg (fun N : Matrix (Unit ⊕ {a : J // a≠i}) (Unit ⊕ {a : J // a≠i}) ℂ ↦
    N (.inl ()) (.inl ())) h'
  have h01 := congrArg (fun N : Matrix (Unit ⊕ {a : J // a≠i}) (Unit ⊕ {a : J // a≠i}) ℂ ↦
    N (.inl ()) (.inr k)) h'
  have h10 := congrArg (fun N : Matrix (Unit ⊕ {a : J // a≠i}) (Unit ⊕ {a : J // a≠i}) ℂ ↦
    N (.inr j) (.inl ())) h'
  have h11 := congrArg (fun N : Matrix (Unit ⊕ {a : J // a≠i}) (Unit ⊕ {a : J // a≠i}) ℂ ↦
    N (.inr j) (.inr k)) h'
  change M⁻¹ i i=H () () at h00
  change M⁻¹ i k.val=-(H*R) () k at h01
  change M⁻¹ j.val i=-(L*H) j () at h10
  change M⁻¹ j.val k.val=D⁻¹ j k+(L*H*R) j k at h11
  change _=M⁻¹ i i*(M⁻¹ j.val k.val-D⁻¹ j k)
  rw [h00,h01,h10,h11]
  simp only [Matrix.mul_apply,Finset.univ_unique,Finset.sum_singleton]
  ring

end NHBandPoisson
