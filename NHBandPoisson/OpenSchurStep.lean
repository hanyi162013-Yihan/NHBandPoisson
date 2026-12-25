module

public import NHBandPoisson.SchurGapBoundary
public import NHBandPoisson.OpenBox
public import NHBandPoisson.BlockUnitary

/-! The first-block Schur step on a path. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

def firstBlockSplit (W n : ℕ) : Fin W ⊕ Site W n ≃ Site W (n+1) where
  toFun := Sum.elim (fun r ↦ (0,r)) (fun j ↦ (j.1.succ,j.2))
  invFun := fun j ↦ Fin.cases (Sum.inl j.2) (fun b ↦ Sum.inr (b,j.2)) j.1
  left_inv := by intro i; cases i <;> rfl
  right_inv := by
    rintro ⟨b,r⟩
    refine Fin.cases ?_ (fun j ↦ ?_) b <;> rfl

def openTailSite {W n : ℕ} (j : Site W n) : Site W (n+1) := (j.1.succ,j.2)

def openTailMatrix {W n : ℕ} (A : BandMatrix W (n+1)) : BandMatrix W n :=
  A.submatrix openTailSite openTailSite

theorem openAdjacent_zero_succ_iff {n : ℕ} (j : Fin (n+1)) :
    OpenAdjacent (0 : Fin (n+2)) j.succ ↔ j=0 := by
  constructor
  · rintro (h | h | h)
    · exact (Fin.succ_ne_zero _ h.symm).elim
    · apply Fin.ext
      simp only [Fin.val_zero,Fin.val_succ] at h ⊢
      omega
    · simp at h
  · rintro rfl
    exact Or.inr (Or.inl rfl)

/-- Removing the first block propagates an off-diagonal Green block
through the only bond that leads into the remaining path. -/
theorem openResolvent_firstBlock_step {W n : ℕ} (A : BandMatrix W (n+2))
    (hSparse : ∀ i j : Site W (n+2), ¬OpenAdjacent i.1 j.1 → A i j=0)
    (hM : A.det≠0) (hT : (openTailMatrix A : BandMatrix W (n+1)).det≠0) (j : Fin (n+1)) :
    extractBlock A⁻¹ 0 j.succ =
      -(extractBlock A⁻¹ 0 0*extractBlock A 0 (Fin.succ 0)*extractBlock (openTailMatrix A)⁻¹ 0 j) := by
  let e := firstBlockSplit W (n+1)
  let B : Matrix (Fin W) (Site W (n+1)) ℂ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let D := (openTailMatrix A : BandMatrix W (n+1))
  let G := extractBlock A⁻¹ 0 0
  let C : Matrix (Site W (n+1)) (Fin W) ℂ := D⁻¹.submatrix id (fun r ↦ (j,r))
  let p : Fin W ↪ Site W (n+1) := ⟨fun r ↦ (0,r),fun _ _ h ↦ congrArg Prod.snd h⟩
  have hc := submatrix_inv_cross_eq A e hM hT
  have hc' : extractBlock A⁻¹ 0 j.succ = -(G*B*C) := by
    ext i r
    have h := congrArg (fun M : Matrix (Fin W) (Site W (n+1)) ℂ ↦ M i (j,r)) hc
    change A⁻¹ (0,i) (j.succ,r) = -((G*B*D⁻¹) i (j,r)) at h
    change A⁻¹ (0,i) (j.succ,r) = -((G*B*C) i r)
    rw [h]
    rfl
  rw [hc']
  congr 1
  have hB : ∀ u ∉ Set.range p, ∀ v, (G*B) v u=0 := by
    intro u hu v
    have hu0 : u.1≠0 := fun h ↦ hu ⟨u.2,Prod.ext h.symm rfl⟩
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    have hz : B r u=0 := hSparse _ _ (fun h ↦ hu0 ((openAdjacent_zero_succ_iff u.1).mp h))
    rw [hz,mul_zero]
  ext i r
  rw [Matrix.mul_apply,Matrix.mul_apply,
    sum_eq_sum_embedding_of_zero_off_range p (fun u ↦ (G*B) i u*C u r)
      (fun u hu ↦ by rw [hB u hu i,zero_mul])]
  rfl

/-- The first diagonal Green block is the inverse of its own diagonal
matrix plus a shift determined by the exterior blocks. -/
theorem openResolvent_firstBlock_diagonal {W n : ℕ} (A : BandMatrix W (n+1))
    (hM : A.det≠0) (hT : (openTailMatrix A : BandMatrix W n).det≠0) :
    let B := A.submatrix (fun r : Fin W ↦ ((0 : Fin (n+1)),r)) (openTailSite (W := W))
    let C := A.submatrix (openTailSite (W := W)) (fun r : Fin W ↦ ((0 : Fin (n+1)),r))
    extractBlock A⁻¹ 0 0 = (extractBlock A 0 0 - B*(openTailMatrix A)⁻¹*C)⁻¹ := by
  exact submatrix_inv_eq_schur A (firstBlockSplit W n) hM hT

end NHBandPoisson
