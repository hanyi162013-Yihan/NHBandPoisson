module

public import NHBandPoisson.RevisedOpenLongitudinal

/-! The surviving columns are the spectral slot, the n increments,
and the unforced transverse coordinates. The row degree is unchanged
by moving the last amplitude slot to the front. -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedRing
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {μ : Fin (n+1) → ℝ} (a : Fin W) (z : ℂ) (hμ : ∀ i,0<μ i)
  (A : Finset (Fin (n+1))) (j : Insertion n)
  {s : Finset (Site W (n+1))} (hs : s∈transverseDiagonalSubsets a)

def rotated : Fin (n+1) ⊕ Transverse a s ≃ Survivors s :=
  (Equiv.sumCongr (finRotate (n+1)).symm (Equiv.refl _)).trans (slotEquiv a hs)

theorem rotated_left (i : Fin (n+1)) : (rotated a hs (.inl i)).val=slot a i := rfl

theorem rotated_right (i : Transverse a s) : (rotated a hs (.inr i)).val=i.val.val := rfl

theorem rotated_rows (i : Fin (n+1)) :
    rowDegree (fun x ↦ (rotated a hs x).val.1) i=(survivingBlockRows s i).card := by
  rw [rowDegree_apply,← Fintype.card_coe]
  refine Fintype.card_congr ((rotated a hs).subtypeEquiv ?_)
  intro r
  simp [survivingBlockRows]

include hμ

theorem spread_blocks (r : Survivors s) :
    (spreadMatrix a z μ A j s r).submatrix (rotated a hs) (rotated a hs)=
      directSumForms OpenAdjacent (longitudinal (siteFiber μ s z) A j z)
        (colLabel a s) r.val.1 := by
  have hne (i : Fin (n+1)) (l : Transverse a s) : slot a i ≠ l.val.val :=
    fun h ↦ transverse_not_center a l (congrArg Prod.snd h.symm)
  ext i l
  cases i with
  | inl i =>
    cases l with
    | inl l =>
      have he := congrArg (fun M ↦ M i l) (longitudinal_eq a hμ s z A j r.val.1)
      simp only [spreadMatrix,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,
        vecMulVec_apply,baseMatrix,signal,Matrix.of_apply,rotated_left,slot,
        Equiv.apply_symm_apply,and_self,ite_true]
      exact he
    | inr l =>
      simp [spreadMatrix,baseMatrix,signal,vecMulVec_apply,rotated_left,rotated_right,
        transverse_not_center a l,hne,directSumForms]
  | inr i =>
    cases l with
    | inl l =>
      simp [spreadMatrix,baseMatrix,signal,vecMulVec_apply,rotated_left,rotated_right,
        transverse_not_center a i,(hne l i).symm,directSumForms]
    | inr l =>
      have he : i.val.val=l.val.val ↔ i=l :=
        ⟨fun h ↦ Subtype.ext (Subtype.ext h),fun h ↦ h ▸ rfl⟩
      by_cases hi : i=l
      · subst l
        by_cases hp : OpenAdjacent r.val.1 i.val.val.1 <;>
          simp [spreadMatrix,baseMatrix,signal,vecMulVec_apply,rotated_right,
            transverse_not_center a i,directSumForms,transverseForms,colLabel,hp]
      · simp [spreadMatrix,baseMatrix,signal,vecMulVec_apply,rotated_right,
          transverse_not_center a i,directSumForms,transverseForms,hi,he]

include hs in
theorem spread_moment :
    determinantMoment (spreadMatrix a z μ A j s)=Complex.ofReal
      (factorialProduct (fun b ↦ (survivingBlockRows s b).card)*
        factorialProduct (fun b ↦ (survivingBlockRows s b).card-1)*uncut W A j (z,μ,forcedCount s)) := by
  let f := siteFiber μ s z
  let H := longitudinal f A j z
  let c := colLabel a s
  let r := fun x ↦ (rotated a hs x).val.1
  have hr : (rowDegree r : Fin (n+1) → ℕ)=f.a :=
    funext fun i ↦ (rotated_rows a hs i).trans (site_rows μ s z i).symm
  have hc : (rowDegree c : Fin (n+1) → ℕ)=(fun i ↦ f.a i-1) :=
    funext fun i ↦ (slot_columns a hs i).trans (by rw [show f.a i=_ from site_rows μ s z i])
  have he (i : Fin (n+1) ⊕ Transverse a s) :
      (spreadMatrix a z μ A j s (rotated a hs i)).submatrix (rotated a hs) (rotated a hs)=
        (directSumForms OpenAdjacent H c ∘ r) i := spread_blocks a z hμ A j hs _
  rw [← determinantMoment_reindex _ (rotated a hs)]
  simp_rw [he]
  rw [directSum_moment _ H c r (longitudinal_det W A j (z,μ,forcedCount s)),hr,hc]
  have hd : f.a=(fun i ↦ (survivingBlockRows s i).card) := funext (site_rows μ s z)
  have hd' : (fun i ↦ f.a i - 1)=(fun i ↦ (survivingBlockRows s i).card-1) := by rw [hd]
  rw [← hd,← hd']
  rfl

end NHBandPoisson.RevisedOpen
