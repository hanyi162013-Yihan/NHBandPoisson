module

public import NHBandPoisson.OpenGapBond
public import NHBandPoisson.OpenSchurDiagonalVariables

/-! Kept diagonal blocks pass through gap elimination unchanged as
additive diagonal variables. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def liftOpenGapKeptDiagonal (g : Fin (n+1) → ℕ) (Y : Fin (n+1) → BandMatrix W 1) :
    BandMatrix W (openGapCells g) :=
  diagonalBlockMatrix (fun b ↦
    Sum.elim (fun i ↦ extractBlock (Y i) 0 0) (fun _ ↦ 0) ((openGapBlockEquiv g).symm b))

theorem liftOpenGapKeptDiagonal_kept (g : Fin (n+1) → ℕ) (Y : Fin (n+1) → BandMatrix W 1) :
    (liftOpenGapKeptDiagonal g Y).submatrix (openGapKeptSite g) (openGapKeptSite g) =
      diagonalBlockMatrix (fun i ↦ extractBlock (Y i) 0 0) := by
  ext i j
  simp only [liftOpenGapKeptDiagonal,Matrix.submatrix_apply,diagonalBlockMatrix,Matrix.of_apply,openGapKeptSite,
    (openGapKept_injective g).eq_iff]
  have h : (openGapBlockEquiv g).symm (openGapKept g i.1)=Sum.inl i.1 :=
    (openGapBlockEquiv g).symm_apply_apply _
  rw [h]
  rfl

theorem liftOpenGapKeptDiagonal_row_internal (g : Fin (n+1) → ℕ) (Y : Fin (n+1) → BandMatrix W 1)
    (b : Fin (n+1)) (i : Site W (g b)) (j : Site W (openGapCells g)) :
    liftOpenGapKeptDiagonal g Y (openGapInternalSite g b i) j=0 := by
  have h : (openGapBlockEquiv g).symm (openGapInterior g b i.1)=Sum.inr ⟨b,i.1⟩ :=
    (openGapBlockEquiv g).symm_apply_apply _
  simp [liftOpenGapKeptDiagonal,diagonalBlockMatrix,openGapInternalSite,h]

theorem liftOpenGapKeptDiagonal_kept_internal (g : Fin (n+1) → ℕ) (Y : Fin (n+1) → BandMatrix W 1)
    (b : Fin (n+1)) (i : Site W (n+1)) (j : Site W (g b)) :
    liftOpenGapKeptDiagonal g Y (openGapKeptSite g i) (openGapInternalSite g b j)=0 := by
  simp [liftOpenGapKeptDiagonal,diagonalBlockMatrix,openGapKeptSite,openGapInternalSite,openGapKept_ne_interior]

/-- The random kept diagonals enter the compressed chain as independent
additions, while every internal gap and joining factor is unchanged. -/
theorem openGapCompressed_addKeptDiagonal (g : Fin (n+1) → ℕ) (A : BandMatrix W (openGapCells g))
    (Y : Fin (n+1) → BandMatrix W 1) :
    openGapCompressed g (A+liftOpenGapKeptDiagonal g Y) = openAddDiagonal (openGapCompressed g A) Y := by
  let L := liftOpenGapKeptDiagonal g Y
  have hB (b : Fin (n+1)) : openGapEntering g (A+L) b=openGapEntering g A b := by
    ext i j
    simp [openGapEntering,Matrix.submatrix_apply,L,liftOpenGapKeptDiagonal_kept_internal]
  have hD (b : Fin (n+1)) : openGapInternalMatrix g (A+L) b=openGapInternalMatrix g A b := by
    ext i j
    simp [openGapInternalMatrix,Matrix.submatrix_apply,L,liftOpenGapKeptDiagonal_row_internal]
  have hC (b : Fin (n+1)) : openGapLeaving g (A+L) b=openGapLeaving g A b := by
    ext i j
    simp [openGapLeaving,Matrix.submatrix_apply,L,liftOpenGapKeptDiagonal_row_internal]
  unfold openGapCompressed openAddDiagonal
  change (A+L).submatrix (openGapKeptSite g) (openGapKeptSite g)-_ = _
  have hS : (∑ b, openGapEntering g (A+L) b*(openGapInternalMatrix g (A+L) b)⁻¹*openGapLeaving g (A+L) b) =
      ∑ b, openGapEntering g A b*(openGapInternalMatrix g A b)⁻¹*openGapLeaving g A b := by
    apply Finset.sum_congr rfl
    intro b _
    rw [hB,hC,hD]
  rw [hS]
  have hAdd : (A+L).submatrix (openGapKeptSite g) (openGapKeptSite g) =
      A.submatrix (openGapKeptSite g) (openGapKeptSite g)+
        diagonalBlockMatrix (fun j ↦ extractBlock (Y j) 0 0) := by
    change A.submatrix _ _ + L.submatrix _ _ = _
    rw [show L.submatrix (openGapKeptSite g) (openGapKeptSite g) = _ from
      liftOpenGapKeptDiagonal_kept g Y]
  rw [hAdd]
  abel

end NHBandPoisson
