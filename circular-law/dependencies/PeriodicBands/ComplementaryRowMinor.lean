module

public import PeriodicBands.RowEmbeddingRange
public import BernoulliLinearAlgebra.AllMinors

/-! # The coordinate-row complement is the actual ordered complementary minor -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

def complementRowSet (I : Finset ι) : Set.powersetCard ι (Fintype.card ι - I.card) :=
  Set.powersetCard.ofCard (Finset.card_compl I)

def complementColumnSet (I : Finset ι) (J : Set.powersetCard ι I.card) :
    Set.powersetCard ι (Fintype.card ι - I.card) :=
  Set.powersetCard.ofCard (s := J.valᶜ) (by rw [Finset.card_compl, J.property])

def complementaryRowMinor (D : Matrix ι ι ℂ) (I : Finset ι) (J : Set.powersetCard ι I.card) : ℂ :=
  BernoulliLinearAlgebra.minor (Fintype.card ι - I.card) D (complementRowSet I) (complementColumnSet I J)

theorem partial_complement_determinant_norm (D : Matrix ι ι ℂ) (I : Finset ι) (f : I ↪ ι) :
    ‖(partialComplementMatrix D I f).det‖ =
      ‖complementaryRowMinor D I (rowEmbeddingRangeSet I f)‖ := by
  classical
  let R := complementRowSet I
  let C := complementColumnSet I (rowEmbeddingRangeSet I f)
  let eR := (Set.powersetCard.orderIsoOfFin R).toEquiv
  let eC := (Set.powersetCard.orderIsoOfFin C).toEquiv
  let eI : {i : ι // ¬selectedRowPredicate I i} ≃ ↥(Iᶜ : Finset ι) :=
    Equiv.subtypeEquiv (Equiv.refl ι) (by intro i; simp [selectedRowPredicate])
  let e1 := eR.trans eI.symm
  let e2 := eC.trans (rowMatchingComplementEquiv I f).symm
  have hMatrix : (partialComplementMatrix D I f).submatrix e1 e2 =
      D.submatrix (Set.powersetCard.ofFinEmbEquiv.symm R) (Set.powersetCard.ofFinEmbEquiv.symm C) := by
    ext i j
    have hRow : (e1 i).val = (eR i).val := rfl
    have hCol := congrArg Subtype.val ((rowMatchingComplementEquiv I f).apply_symm_apply (eC j))
    change rowMatchingPermutation I f (e2 j) = (eC j).val at hCol
    change D (e1 i) (rowMatchingPermutation I f (e2 j)) = _
    rw [hRow, hCol]
    rfl
  have h := BernoulliLinearAlgebra.norm_det_submatrix_equiv_equiv_complex e1 e2 (partialComplementMatrix D I f)
  rw [hMatrix] at h
  exact h.symm

theorem complementary_row_minor_range_of_bijection (D : Matrix ι ι ℂ) (I : Finset ι)
    (J : Set.powersetCard ι I.card) (e : I ≃ J.val) :
    complementaryRowMinor D I (rowEmbeddingRangeSet I (rowEmbeddingOfBijection I J e)) =
      complementaryRowMinor D I J := by
  congr 1
  apply Subtype.ext
  exact rowEmbeddingRange_of_bijection I J e

end PeriodicBands
