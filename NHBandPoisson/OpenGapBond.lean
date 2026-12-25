module

public import NHBandPoisson.OpenGapCompression

/-! The effective forward bond is either the direct entry block or the
product through the endpoint resolvent of its unique gap. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def openGapFirstSiteEmbedding (W : ℕ) {r : ℕ} (hr : 0<r) : Fin W ↪ Site W r where
  toFun i := (⟨0,hr⟩,i)
  inj' := fun _ _ h ↦ congrArg (fun s : Site W r ↦ s.2) h

def openGapLastSiteEmbedding (W : ℕ) {r : ℕ} (hr : 0<r) : Fin W ↪ Site W r where
  toFun i := (⟨r-1,by omega⟩,i)
  inj' := fun _ _ h ↦ congrArg (fun s : Site W r ↦ s.2) h

theorem openGapForwardCorrection_eq_single (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (hA : openPathSupportedMatrix A) (e : Fin n) (i j : Fin W) :
    (∑ b, (openGapEntering g A b*(openGapInternalMatrix g A b)⁻¹*openGapLeaving g A b)
      (e.castSucc,i) (e.succ,j)) =
      (openGapEntering g A e.castSucc*(openGapInternalMatrix g A e.castSucc)⁻¹*
        openGapLeaving g A e.castSucc) (e.castSucc,i) (e.succ,j) := by
  rw [Fintype.sum_eq_single e.castSucc]
  intro b hb
  have hL : ¬(e.castSucc=b ∨ e.castSucc.val=b.val+1) ∨
      ¬(e.succ=b ∨ e.succ.val=b.val+1) := by
    by_contra! h
    rcases h.1 with h₁ | h₁
    · exact hb h₁.symm
    · rcases h.2 with h₂ | h₂
      · have h := congrArg Fin.val h₂
        simp only [Fin.val_succ,Fin.val_castSucc] at h h₁
        omega
      · simp only [Fin.val_succ,Fin.val_castSucc] at h₂ h₁
        omega
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  rcases hL with h | h
  · have h0 : (openGapEntering g A b*(openGapInternalMatrix g A b)⁻¹) (e.castSucc,i) t=0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun u _ ↦ by
        rw [openGapEntering_apply_zero g A hA b (e.castSucc,i) h u,zero_mul]
    rw [h0,zero_mul]
  · rw [openGapLeaving_apply_zero g A hA b (e.succ,j) h t,mul_zero]

theorem openForwardBlock_gapCompressed_empty (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (hA : openPathSupportedMatrix A) (e : Fin n) (he : g e.castSucc=0) :
    openForwardBlock (openGapCompressed g A) e=extractBlock A (openGapKept g e.castSucc) (openGapKept g e.succ) := by
  ext i j
  unfold openForwardBlock extractBlock openGapCompressed
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.sub_apply,Matrix.sum_apply,
    openGapForwardCorrection_eq_single g A hA e i j]
  have : IsEmpty (Site W (g e.castSucc)) := ⟨fun t ↦ by have := t.1.isLt; omega⟩
  simp [Matrix.mul_apply,Matrix.submatrix_apply,openGapKeptSite]

def openGapForwardEntrance (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (e : Fin n) (he : 0<g e.castSucc) : Matrix (Fin W) (Fin W) ℂ :=
  (openGapEntering g A e.castSucc).submatrix (fun i ↦ (e.castSucc,i)) (openGapFirstSiteEmbedding W he)

def openGapForwardExit (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (e : Fin n) (he : 0<g e.castSucc) : Matrix (Fin W) (Fin W) ℂ :=
  (openGapLeaving g A e.castSucc).submatrix (openGapLastSiteEmbedding W he) (fun j ↦ (e.succ,j))

noncomputable def openGapForwardInternal (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (e : Fin n) (he : 0<g e.castSucc) : Matrix (Fin W) (Fin W) ℂ :=
  (openGapInternalMatrix g A e.castSucc)⁻¹.submatrix (openGapFirstSiteEmbedding W he) (openGapLastSiteEmbedding W he)

/-- Across a nonempty gap, the complete off-diagonal term is the
entering bond, the internal endpoint resolvent, and the leaving bond. -/
theorem openForwardBlock_gapCompressed_nonempty (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (hA : openPathSupportedMatrix A) (e : Fin n) (he : 0<g e.castSucc) :
    openForwardBlock (openGapCompressed g A) e =
      -(openGapForwardEntrance g A e he*openGapForwardInternal g A e he*openGapForwardExit g A e he) := by
  let b := e.castSucc
  let c := e.succ
  let B : Matrix (Fin W) (Site W (g b)) ℂ := (openGapEntering g A b).submatrix (fun i ↦ (b,i)) id
  let C : Matrix (Site W (g b)) (Fin W) ℂ := (openGapLeaving g A b).submatrix id (fun i ↦ (c,i))
  let D := (openGapInternalMatrix g A b)⁻¹
  let u := openGapFirstSiteEmbedding W he
  let v := openGapLastSiteEmbedding W he
  have hbc : b.val+1=c.val := rfl
  have hDirect (i j : Fin W) : A (openGapKeptSite g (b,i)) (openGapKeptSite g (c,j))=0 := by
    apply hA
    intro h
    rcases (openAdjacent_gapKept_iff g b c).mp h with h | h | h
    · have h' := congrArg Fin.val h
      omega
    · exact (Nat.ne_of_gt he) h.2
    · omega
  have hB (r : Site W (g b)) (hr : r∉Set.range u) (i : Fin W) : B i r=0 := by
    apply hA
    intro h
    rcases (openAdjacent_gapKept_interior_iff g b b r.1).mp h with h | h
    · exact hr ⟨r.2,Prod.ext (Fin.ext h.2.symm) rfl⟩
    · omega
  have hC (r : Site W (g b)) (hr : r∉Set.range v) (i : Fin W) : C r i=0 := by
    apply hA
    intro h
    rcases (openAdjacent_gapKept_interior_iff g c b r.1).mp (openAdjacent_comm.mp h) with h | h
    · have h' := congrArg Fin.val h.1
      omega
    · apply hr
      refine ⟨r.2,Prod.ext (Fin.ext ?_) rfl⟩
      change g b-1=r.1.val
      have hb := h.2
      omega
  have hProd := schurGap_mul_eq_boundary B D C u v hB hC
  have hEq (i j : Fin W) :
      (openGapEntering g A b*D*openGapLeaving g A b) (b,i) (c,j) = (B*D*C) i j := rfl
  ext i j
  unfold openForwardBlock extractBlock openGapCompressed
  rw [Matrix.of_apply,Matrix.sub_apply,Matrix.sum_apply,openGapForwardCorrection_eq_single g A hA e i j]
  change A (openGapKeptSite g (b,i)) (openGapKeptSite g (c,j))-
      (openGapEntering g A b*D*openGapLeaving g A b) (b,i) (c,j) = _
  rw [hDirect,hEq,hProd,zero_sub]
  rfl

end NHBandPoisson
