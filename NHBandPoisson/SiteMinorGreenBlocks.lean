module

public import NHBandPoisson.SiteMinorBlockSchur

/-! Green blocks of a single-site minor in terms of the resolvent of
the exterior of its shortened block. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

def shortenedJoiningCol (T : BandMatrix W ℓ) (a : Site W ℓ) (b : DeletedBlock a.1) :
    Matrix (Fin W) (ShortenedBlock a) ℂ :=
  (shortenedBlockCol T a).submatrix (fun i ↦ (b,i)) id

def shortenedJoiningRow (T : BandMatrix W ℓ) (a : Site W ℓ) (b : DeletedBlock a.1) :
    Matrix (ShortenedBlock a) (Fin W) ℂ :=
  (shortenedBlockRow T a).submatrix id (fun i ↦ (b,i))

noncomputable def deletedBlockGreen (T : BandMatrix W ℓ) (a : Fin ℓ) (b c : DeletedBlock a) :
    Matrix (Fin W) (Fin W) ℂ :=
  deletedBlockExtract (deletedBlockMatrix T a)⁻¹ b c

noncomputable def exteriorToShortened (T : BandMatrix W ℓ) (a : Site W ℓ) (b : DeletedBlock a.1) :
    Matrix (Fin W) (ShortenedBlock a) ℂ :=
  ∑ u : DeletedBlock a.1, deletedBlockGreen T a.1 b u * shortenedJoiningCol T a u

noncomputable def shortenedToExterior (T : BandMatrix W ℓ) (a : Site W ℓ) (b : DeletedBlock a.1) :
    Matrix (ShortenedBlock a) (Fin W) ℂ :=
  ∑ u : DeletedBlock a.1, shortenedJoiningRow T a u * deletedBlockGreen T a.1 u b

theorem exteriorToShortened_eq_submatrix (T : BandMatrix W ℓ) (a : Site W ℓ) (b : DeletedBlock a.1) :
    exteriorToShortened T a b =
      ((deletedBlockMatrix T a.1)⁻¹ * shortenedBlockCol T a).submatrix (fun i ↦ (b,i)) id := by
  ext i j
  simp only [exteriorToShortened,Matrix.submatrix_apply,Matrix.sum_apply,id_eq]
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rfl

theorem shortenedToExterior_eq_submatrix (T : BandMatrix W ℓ) (a : Site W ℓ) (b : DeletedBlock a.1) :
    shortenedToExterior T a b =
      (shortenedBlockRow T a * (deletedBlockMatrix T a.1)⁻¹).submatrix id (fun j ↦ (b,j)) := by
  ext i j
  simp only [shortenedToExterior,Matrix.submatrix_apply,Matrix.sum_apply,id_eq]
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rfl

theorem principalMinor_inv_shortenedBlock_apply (T : BandMatrix W ℓ) (a : Site W ℓ)
    (hT : (principalMinor T a).det ≠ 0) (hH : (deletedBlockMatrix T a.1).det ≠ 0)
    (i j : ShortenedBlock a) :
    (principalMinor T a)⁻¹ (shortenedBlockInMinor a i) (shortenedBlockInMinor a j) =
      shortenedBlockSchurInverse T a i j :=
  congrArg (fun M : Matrix (ShortenedBlock a ⊕ DeletedBlockSite W a.1)
    (ShortenedBlock a ⊕ DeletedBlockSite W a.1) ℂ ↦ M (.inl i) (.inl j))
    (principalMinor_inv_reindex_shortenedBlock T a hT hH)

theorem principalMinor_inv_shortenedToExterior_submatrix (T : BandMatrix W ℓ) (a : Site W ℓ)
    (hT : (principalMinor T a).det ≠ 0) (hH : (deletedBlockMatrix T a.1).det ≠ 0) (c : DeletedBlock a.1) :
    (principalMinor T a)⁻¹.submatrix (shortenedBlockInMinor a) (fun j ↦ exteriorBlockInMinor a (c,j)) =
      -(shortenedBlockSchurInverse T a * shortenedToExterior T a c) := by
  let S := shortenedBlockSchurInverse T a
  let B := shortenedBlockRow T a
  let H := (deletedBlockMatrix T a.1)⁻¹
  rw [shortenedToExterior_eq_submatrix]
  have h := Matrix.submatrix_mul S (B*H) id id (fun j : Fin W ↦ (c,j)) Function.bijective_id
  change (S*(B*H)).submatrix id (fun j : Fin W ↦ (c,j)) =
    S*(B*H).submatrix id (fun j : Fin W ↦ (c,j)) at h
  rw [← h,← Matrix.mul_assoc]
  ext i j
  exact congrArg (fun M : Matrix (ShortenedBlock a ⊕ DeletedBlockSite W a.1)
    (ShortenedBlock a ⊕ DeletedBlockSite W a.1) ℂ ↦ M (.inl i) (.inr (c,j)))
    (principalMinor_inv_reindex_shortenedBlock T a hT hH)

theorem principalMinor_inv_exteriorToShortened_submatrix (T : BandMatrix W ℓ) (a : Site W ℓ)
    (hT : (principalMinor T a).det ≠ 0) (hH : (deletedBlockMatrix T a.1).det ≠ 0) (b : DeletedBlock a.1) :
    (principalMinor T a)⁻¹.submatrix (fun i ↦ exteriorBlockInMinor a (b,i)) (shortenedBlockInMinor a) =
      -(exteriorToShortened T a b * shortenedBlockSchurInverse T a) := by
  let H := (deletedBlockMatrix T a.1)⁻¹
  let C := shortenedBlockCol T a
  let S := shortenedBlockSchurInverse T a
  rw [exteriorToShortened_eq_submatrix]
  have h := Matrix.submatrix_mul (H*C) S (fun i : Fin W ↦ (b,i)) id id Function.bijective_id
  change ((H*C)*S).submatrix (fun i : Fin W ↦ (b,i)) id =
    (H*C).submatrix (fun i : Fin W ↦ (b,i)) id*S at h
  rw [← h]
  ext i j
  exact congrArg (fun M : Matrix (ShortenedBlock a ⊕ DeletedBlockSite W a.1)
    (ShortenedBlock a ⊕ DeletedBlockSite W a.1) ℂ ↦ M (.inr (b,i)) (.inl j))
    (principalMinor_inv_reindex_shortenedBlock T a hT hH)

theorem principalMinor_inv_exterior_submatrix (T : BandMatrix W ℓ) (a : Site W ℓ)
    (hT : (principalMinor T a).det ≠ 0) (hH : (deletedBlockMatrix T a.1).det ≠ 0)
    (b c : DeletedBlock a.1) :
    (principalMinor T a)⁻¹.submatrix (fun i ↦ exteriorBlockInMinor a (b,i))
      (fun j ↦ exteriorBlockInMinor a (c,j)) =
      deletedBlockGreen T a.1 b c + exteriorToShortened T a b *
        shortenedBlockSchurInverse T a * shortenedToExterior T a c := by
  let H := (deletedBlockMatrix T a.1)⁻¹
  let C := shortenedBlockCol T a
  let B := shortenedBlockRow T a
  let S := shortenedBlockSchurInverse T a
  let e (i : Fin W) : DeletedBlockSite W a.1 := (b,i)
  let f (j : Fin W) : DeletedBlockSite W a.1 := (c,j)
  rw [exteriorToShortened_eq_submatrix,shortenedToExterior_eq_submatrix]
  have hL := Matrix.submatrix_mul (H*C) S e id id Function.bijective_id
  change (H*C*S).submatrix e id = (H*C).submatrix e id*S at hL
  have hR := Matrix.submatrix_mul (H*C*S) (B*H) e id f Function.bijective_id
  rw [← hL,← hR,← Matrix.mul_assoc]
  ext i j
  exact congrArg (fun M : Matrix (ShortenedBlock a ⊕ DeletedBlockSite W a.1)
    (ShortenedBlock a ⊕ DeletedBlockSite W a.1) ℂ ↦ M (.inr (b,i)) (.inr (c,j)))
    (principalMinor_inv_reindex_shortenedBlock T a hT hH)

end NHBandPoisson
