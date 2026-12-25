module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Multilinear.Curry

/-! Exact expansion of the determinant in the diagonal entries supplied by a radial matrix. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Each choice of diagonal entries leaves the principal determinant on the other indices. -/
theorem det_add_diagonal_eq_sum_principal {A : Type*} [CommRing A]
    (M : Matrix I I A) (d : I → A) :
    (M+Matrix.diagonal d).det =
      ∑ s : Finset I, (∏ i ∈ sᶜ, d i) *
        (M.submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det := by
  let D := (Matrix.detRowAlternating : (I → A) [⋀^I]→ₗ[A] A)
  change D ((fun i ↦ M i)+(fun i ↦ Matrix.diagonal d i)) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  let M₀ := Matrix.of (s.piecewise M.row (1 : Matrix I I A).row)
  have h : s.piecewise (fun i ↦ M i) (fun i ↦ Matrix.diagonal d i) =
      fun i ↦ (if i ∈ s then 1 else d i) • M₀ i := by
    funext i j
    by_cases hi : i ∈ s
    · simp [Finset.piecewise,hi,M₀,Matrix.row]
    · simp only [Finset.piecewise,ite_eq_right hi,M₀,Matrix.of_apply,Matrix.row,
        Pi.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.diagonal_apply]
      split_ifs <;> simp
  rw [h]
  have hMap := D.map_smul_univ (fun i ↦ if i ∈ s then 1 else d i) (fun i j ↦ M₀ i j)
  change (D (fun i ↦ (if i ∈ s then 1 else d i) • (fun j ↦ M₀ i j))) = _
  rw [hMap,smul_eq_mul]
  change (∏ i, if i ∈ s then 1 else d i)*M₀.det = _
  rw [Matrix.det_piecewise_one_eq_submatrix_det]
  congr 1
  have h' (i : I) : (if i ∈ s then 1 else d i) = if i ∈ sᶜ then d i else 1 := by
    by_cases hi : i ∈ s <;> simp [hi]
  simp only [h',Finset.prod_ite_mem,Finset.univ_inter]

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem det_fromBlocks_piecewise_identity {A : Type*} [CommRing A]
    (s : Finset I) (P : Matrix I J A) (Q : Matrix J I A) (C : Matrix J J A) :
    let H := Matrix.fromBlocks (0 : Matrix I I A) P Q C
    let T := Matrix.of (Sum.elim (s.piecewise (fun i ↦ H (Sum.inl i))
      (fun i ↦ (1 : Matrix (I ⊕ J) (I ⊕ J) A) (Sum.inl i))) (fun j ↦ H (Sum.inr j)))
    T.det = (Matrix.fromBlocks (0 : Matrix s s A) (P.submatrix Subtype.val id)
      (Q.submatrix id Subtype.val) C).det := by
  intro H T
  let U := {i : I // i ∉ s}
  let e : ((s ⊕ J) ⊕ U) ≃ I ⊕ J :=
    (Equiv.sumAssoc s J U).trans (((Equiv.refl s).sumCongr (Equiv.sumComm J U)).trans
      ((Equiv.sumAssoc s U J).symm.trans ((Equiv.sumCompl (fun i : I ↦ i ∈ s)).sumCongr (Equiv.refl J))))
  let K := Matrix.fromBlocks (0 : Matrix s s A) (P.submatrix Subtype.val id)
      (Q.submatrix id Subtype.val) C
  let H₀ : Matrix (s ⊕ J) U A := Matrix.of (fun a b ↦ H (e (Sum.inl a)) (Sum.inl b.val))
  have he₁ (i : s) : e (Sum.inl (Sum.inl i)) = Sum.inl i.val := rfl
  have he₂ (j : J) : e (Sum.inl (Sum.inr j)) = Sum.inr j := rfl
  have he₃ (i : U) : e (Sum.inr i) = Sum.inl i.val := rfl
  have hT : T.submatrix e e = Matrix.fromBlocks K H₀ 0 1 := by
    ext ((i|i)|i) ((j|j)|j) <;>
      simp [T,K,H₀,Finset.piecewise,H,he₁,he₂,he₃,Matrix.one_apply]
    · have hi := i.property
      have hj := j.property
      by_cases h : i.val=j.val
      · exact (hi (h ▸ hj)).elim
      · simp [hi,h]
    · simp [i.property]
    · simp only [i.property,ite_false,Matrix.one_apply,Sum.inl.injEq]
      have hh : i.val=j.val ↔ i=j := Subtype.val_injective.eq_iff
      simp only [hh]
  rw [← Matrix.det_submatrix_equiv_self e T,hT,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

/-- The upper radial diagonal expands in principal bordered determinants. -/
theorem det_fromBlocks_diagonal_eq_sum_bordered {A : Type*} [CommRing A]
    (d : I → A) (P : Matrix I J A) (Q : Matrix J I A) (C : Matrix J J A) :
    (Matrix.fromBlocks (Matrix.diagonal d) P Q C).det =
      ∑ s : Finset I, (∏ i ∈ sᶜ, d i) *
        (Matrix.fromBlocks (0 : Matrix s s A) (P.submatrix Subtype.val id)
          (Q.submatrix id Subtype.val) C).det := by
  let H := Matrix.fromBlocks (0 : Matrix I I A) P Q C
  let δ := Matrix.diagonal (Sum.elim d (fun _ : J ↦ (0:A)))
  let upper (i : I) (j : I ⊕ J) := H (Sum.inl i) j
  let diagonal (i : I) (j : I ⊕ J) := δ (Sum.inl i) j
  let lower (i : J) (j : I ⊕ J) := H (Sum.inr i) j
  let D : MultilinearMap A (fun _ : I ⊕ J ↦ (I ⊕ J) → A) A :=
    Matrix.detRowAlternating.toMultilinearMap
  have h := congrArg (fun f : MultilinearMap A (fun _ : J ↦ (I ⊕ J) → A) A ↦ f lower)
    (D.currySum.map_add_univ upper diagonal)
  simp only [_root_.sum_apply,MultilinearMap.currySum_apply'] at h
  have hL : D (Sum.elim (upper+diagonal) lower) = (Matrix.fromBlocks (Matrix.diagonal d) P Q C).det := by
    change (Matrix.of (Sum.elim (upper+diagonal) lower)).det = _
    congr 1
    ext (i|i) (j|j) <;> simp [upper,diagonal,lower,H,δ,Matrix.diagonal_apply]
  rw [hL] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro s _
  let T := Matrix.of (Sum.elim (s.piecewise upper
      (fun i ↦ (1 : Matrix (I ⊕ J) (I ⊕ J) A) (Sum.inl i))) lower)
  let c : I ⊕ J → A := Sum.elim (fun i ↦ if i ∈ s then 1 else d i) (fun _ ↦ 1)
  have hRow : Sum.elim (s.piecewise upper diagonal) lower =
      fun i ↦ c i • (fun j ↦ T i j) := by
    funext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [c,T,diagonal,δ,Finset.piecewise,Matrix.diagonal_apply] <;>
        split_ifs <;> simp_all
    rw [Matrix.one_apply]
    by_cases h : i=j <;> simp [h]
  rw [hRow,D.map_smul_univ,smul_eq_mul]
  change (∏ i, c i)*T.det = _
  have hProd : (∏ i, c i) = ∏ i ∈ sᶜ, d i := by
    have h' (i : I) : (if i ∈ s then 1 else d i) = if i ∈ sᶜ then d i else 1 := by
      by_cases hi : i ∈ s <;> simp [hi]
    simp only [Fintype.prod_sum_type,c,Sum.elim_inl,Sum.elim_inr,h',Finset.prod_ite_mem,
      Finset.univ_inter,Finset.prod_const_one,mul_one]
  rw [hProd,det_fromBlocks_piecewise_identity s P Q C]

end NHBandPoisson
