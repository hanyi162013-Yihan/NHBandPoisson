module

public import NHBandPoisson.DeletedBlockSchur

/-! Split a single-site principal minor into its shortened block and
the complement of that block. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev ShortenedBlock (a : Site W ℓ) := {j : Fin W // j ≠ a.2}

def shortenedBlockSite (a : Site W ℓ) : ShortenedBlock a ↪ Site W ℓ :=
  (Function.Embedding.subtype _).trans (blockSiteEmbedding W a.1)

def shortenedBlockInMinor (a : Site W ℓ) : ShortenedBlock a ↪ DeletedSite a :=
  ⟨fun j ↦ ⟨shortenedBlockSite a j, fun h ↦ j.property (congrArg Prod.snd h)⟩,
    fun _ _ h ↦ (shortenedBlockSite a).injective (congrArg Subtype.val h)⟩

def exteriorBlockInMinor (a : Site W ℓ) : DeletedBlockSite W a.1 ↪ DeletedSite a :=
  ⟨fun j ↦ ⟨deletedBlockSiteEmbedding W a.1 j, fun h ↦ j.1.property (congrArg Prod.fst h)⟩,
    fun _ _ h ↦ (deletedBlockSiteEmbedding W a.1).injective (congrArg Subtype.val h)⟩

def siteMinorBlockSplit (a : Site W ℓ) : ShortenedBlock a ⊕ DeletedBlockSite W a.1 ≃ DeletedSite a where
  toFun := Sum.elim (shortenedBlockInMinor a) (exteriorBlockInMinor a)
  invFun i := if h : i.val.1 = a.1 then .inl ⟨i.val.2, fun hj ↦ i.property (Prod.ext h hj)⟩
    else .inr (⟨i.val.1,h⟩,i.val.2)
  left_inv i := by
    rcases i with i | ⟨j,k⟩
    · change (if h : a.1=a.1 then (Sum.inl i : ShortenedBlock a ⊕ DeletedBlockSite W a.1)
          else .inr (⟨a.1,h⟩,i.val)) = _
      rw [dite_eq_left rfl]
    · change (if h : j.val=a.1 then (Sum.inl _ : ShortenedBlock a ⊕ DeletedBlockSite W a.1)
          else .inr (⟨j.val,h⟩,k)) = _
      rw [dite_eq_right j.property]
  right_inv i := by
    change Sum.elim (shortenedBlockInMinor a) (exteriorBlockInMinor a)
      (if h : i.val.1 = a.1 then .inl ⟨i.val.2, fun hj ↦ i.property (Prod.ext h hj)⟩
        else .inr (⟨i.val.1,h⟩,i.val.2)) = _
    by_cases h : i.val.1 = a.1
    · rw [dite_eq_left h]
      exact Subtype.ext (Prod.ext h.symm rfl)
    · rw [dite_eq_right h]
      rfl

def shortenedDiagonalBlock (T : BandMatrix W ℓ) (a : Site W ℓ) :
    Matrix (ShortenedBlock a) (ShortenedBlock a) ℂ :=
  T.submatrix (shortenedBlockSite a) (shortenedBlockSite a)

def shortenedBlockRow (T : BandMatrix W ℓ) (a : Site W ℓ) :
    Matrix (ShortenedBlock a) (DeletedBlockSite W a.1) ℂ :=
  T.submatrix (shortenedBlockSite a) (deletedBlockSiteEmbedding W a.1)

def shortenedBlockCol (T : BandMatrix W ℓ) (a : Site W ℓ) :
    Matrix (DeletedBlockSite W a.1) (ShortenedBlock a) ℂ :=
  T.submatrix (deletedBlockSiteEmbedding W a.1) (shortenedBlockSite a)

noncomputable def shortenedBlockSchurShift (T : BandMatrix W ℓ) (a : Site W ℓ) :
    Matrix (ShortenedBlock a) (ShortenedBlock a) ℂ :=
  -(shortenedBlockRow T a * (deletedBlockMatrix T a.1)⁻¹ * shortenedBlockCol T a)

noncomputable def shortenedBlockSchurInverse (T : BandMatrix W ℓ) (a : Site W ℓ) :
    Matrix (ShortenedBlock a) (ShortenedBlock a) ℂ :=
  (shortenedBlockSchurShift T a + shortenedDiagonalBlock T a)⁻¹

theorem shortenedBlockSchurShift_eq_of_exterior {a : Site W ℓ} {T U : BandMatrix W ℓ}
    (h : blockExteriorEq a.1 T U) : shortenedBlockSchurShift T a = shortenedBlockSchurShift U a := by
  have hR : shortenedBlockRow T a = shortenedBlockRow U a := by
    ext i j
    exact h _ _ (Or.inr j.1.property)
  have hC : shortenedBlockCol T a = shortenedBlockCol U a := by
    ext i j
    exact h _ _ (Or.inl i.1.property)
  rw [shortenedBlockSchurShift,hR,hC,deletedBlockMatrix_eq_of_exterior h]
  rfl

theorem measurable_shortenedBlockSchurShift (a : Site W ℓ) :
    Measurable (fun T : BandMatrix W ℓ ↦ shortenedBlockSchurShift T a) := by
  have hR : Measurable (fun T : BandMatrix W ℓ ↦ shortenedBlockRow T a) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hC : Measurable (fun T : BandMatrix W ℓ ↦ shortenedBlockCol T a) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hD : Measurable (fun T : BandMatrix W ℓ ↦ (deletedBlockMatrix T a.1)⁻¹) :=
    measurable_complexMatrixInverse.comp (continuous_id.matrix_submatrix _ _).measurable
  exact (measurable_matrixMul_complex (measurable_matrixMul_complex hR hD) hC).neg

theorem principalMinor_reindex_shortenedBlock (T : BandMatrix W ℓ) (a : Site W ℓ) :
    (principalMinor T a).submatrix (siteMinorBlockSplit a) (siteMinorBlockSplit a) =
      Matrix.fromBlocks (shortenedDiagonalBlock T a) (shortenedBlockRow T a)
        (shortenedBlockCol T a) (deletedBlockMatrix T a.1) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem principalMinor_inv_reindex_shortenedBlock (T : BandMatrix W ℓ) (a : Site W ℓ)
    (hT : (principalMinor T a).det ≠ 0) (hH : (deletedBlockMatrix T a.1).det ≠ 0) :
    (principalMinor T a)⁻¹.submatrix (siteMinorBlockSplit a) (siteMinorBlockSplit a) =
      Matrix.fromBlocks (shortenedBlockSchurInverse T a)
        (-(shortenedBlockSchurInverse T a * shortenedBlockRow T a * (deletedBlockMatrix T a.1)⁻¹))
        (-((deletedBlockMatrix T a.1)⁻¹ * shortenedBlockCol T a * shortenedBlockSchurInverse T a))
        ((deletedBlockMatrix T a.1)⁻¹ + (deletedBlockMatrix T a.1)⁻¹ * shortenedBlockCol T a *
          shortenedBlockSchurInverse T a * shortenedBlockRow T a * (deletedBlockMatrix T a.1)⁻¹) := by
  have h := principalMinor_reindex_shortenedBlock T a
  have hM : (Matrix.fromBlocks (shortenedDiagonalBlock T a) (shortenedBlockRow T a)
      (shortenedBlockCol T a) (deletedBlockMatrix T a.1)).det ≠ 0 := by
    rw [← h,Matrix.det_submatrix_equiv_self]
    exact hT
  have hS : shortenedBlockSchurInverse T a = (shortenedDiagonalBlock T a -
      shortenedBlockRow T a * (deletedBlockMatrix T a.1)⁻¹ * shortenedBlockCol T a)⁻¹ := by
    unfold shortenedBlockSchurInverse shortenedBlockSchurShift
    congr 1
    abel
  rw [← Matrix.inv_submatrix_equiv,h,inv_fromBlocks₂₂_eq _ _ _ _ hH hM,hS]

end NHBandPoisson
