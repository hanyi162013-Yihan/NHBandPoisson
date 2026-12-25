module

public import NHBandPoisson.SiteMinorBoundaryMoments

/-! Bound each minor Green entry by its exterior term and the
correction through the shortened block. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def scalarSquarePower (p : ℝ) (u : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖u‖^2)^p)

theorem scalarSquarePower_le_squareMassPower {I J : Type*} [Fintype I] [Fintype J]
    {p : ℝ} (hp : 0≤p) (M : Matrix I J ℂ) (i : I) (j : J) :
    scalarSquarePower p (M i j) ≤ squareMassPower p M :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (sq_nonneg _) (norm_sq_le_matrixSquareMass M i j) hp)

noncomputable def minorGreenLeftFactor (p : ℝ) (T : BandMatrix W ℓ) (a : Site W ℓ) (x : DeletedSite a) : ℝ≥0∞ :=
  if h : x.val.1=a.1 then 1 else squareMassPower p (exteriorToShortened T a ⟨x.val.1,h⟩)

noncomputable def minorGreenRightFactor (p : ℝ) (T : BandMatrix W ℓ) (a : Site W ℓ) (y : DeletedSite a) : ℝ≥0∞ :=
  if h : y.val.1=a.1 then 1 else squareMassPower p (shortenedToExterior T a ⟨y.val.1,h⟩)

noncomputable def minorGreenExteriorFactor (p : ℝ) (T : BandMatrix W ℓ) (a : Site W ℓ)
    (x y : DeletedSite a) : ℝ≥0∞ :=
  if h : x.val.1≠a.1 ∧ y.val.1≠a.1 then
    squareMassPower p (deletedBlockGreen T a.1 ⟨x.val.1,h.1⟩ ⟨y.val.1,h.2⟩) else 0

@[simp] theorem siteMinorBlockSplit_inl (a : Site W ℓ) (i : ShortenedBlock a) :
    siteMinorBlockSplit a (.inl i) = shortenedBlockInMinor a i := rfl

@[simp] theorem siteMinorBlockSplit_inr (a : Site W ℓ) (i : DeletedBlockSite W a.1) :
    siteMinorBlockSplit a (.inr i) = exteriorBlockInMinor a i := rfl

@[simp] theorem shortenedBlockInMinor_block (a : Site W ℓ) (i : ShortenedBlock a) :
    (shortenedBlockInMinor a i).val.1 = a.1 := rfl

@[simp] theorem exteriorBlockInMinor_block (a : Site W ℓ) (i : DeletedBlockSite W a.1) :
    (exteriorBlockInMinor a i).val.1 = i.1.val := rfl

@[simp] theorem scalarSquarePower_neg (p : ℝ) (u : ℂ) :
    scalarSquarePower p (-u) = scalarSquarePower p u := by simp only [scalarSquarePower,norm_neg]

theorem scalarSquarePower_principalMinor_inv_le (T : BandMatrix W ℓ) (a : Site W ℓ)
    (hT : (principalMinor T a).det ≠ 0) (hH : (deletedBlockMatrix T a.1).det ≠ 0)
    (x y : DeletedSite a) {p : ℝ} (hp : 0<p) (hp' : p≤1/2) :
    scalarSquarePower p ((principalMinor T a)⁻¹ x y) ≤ minorGreenExteriorFactor p T a x y +
      squareMassPower p (shortenedBlockSchurInverse T a) *
        (minorGreenLeftFactor p T a x * minorGreenRightFactor p T a y) := by
  obtain ⟨x,rfl⟩ := (siteMinorBlockSplit a).surjective x
  obtain ⟨y,rfl⟩ := (siteMinorBlockSplit a).surjective y
  rcases x with i | ⟨b,i⟩ <;> rcases y with j | ⟨c,j⟩ <;>
    simp only [siteMinorBlockSplit_inl,siteMinorBlockSplit_inr]
  · rw [principalMinor_inv_shortenedBlock_apply T a hT hH]
    simpa [minorGreenExteriorFactor,minorGreenLeftFactor,minorGreenRightFactor] using
      scalarSquarePower_le_squareMassPower hp.le (shortenedBlockSchurInverse T a) i j
  · have h := congrArg (fun M : Matrix (ShortenedBlock a) (Fin W) ℂ ↦ M i j)
      (principalMinor_inv_shortenedToExterior_submatrix T a hT hH c)
    change (principalMinor T a)⁻¹ (shortenedBlockInMinor a i) (exteriorBlockInMinor a (c,j)) =
      (-(shortenedBlockSchurInverse T a * shortenedToExterior T a c)) i j at h
    rw [h,Matrix.neg_apply,scalarSquarePower_neg]
    simpa [minorGreenExteriorFactor,minorGreenLeftFactor,minorGreenRightFactor,c.property] using
      (scalarSquarePower_le_squareMassPower hp.le
        (shortenedBlockSchurInverse T a * shortenedToExterior T a c) i j).trans
        (squareMassPower_mul_le hp.le _ _)
  · have h := congrArg (fun M : Matrix (Fin W) (ShortenedBlock a) ℂ ↦ M i j)
      (principalMinor_inv_exteriorToShortened_submatrix T a hT hH b)
    change (principalMinor T a)⁻¹ (exteriorBlockInMinor a (b,i)) (shortenedBlockInMinor a j) =
      (-(exteriorToShortened T a b * shortenedBlockSchurInverse T a)) i j at h
    rw [h,Matrix.neg_apply,scalarSquarePower_neg]
    simpa [minorGreenExteriorFactor,minorGreenLeftFactor,minorGreenRightFactor,b.property] using
      (scalarSquarePower_le_squareMassPower hp.le
        (exteriorToShortened T a b * shortenedBlockSchurInverse T a) i j).trans
        ((squareMassPower_mul_le hp.le _ _).trans_eq (mul_comm ..))
  · have h := congrArg (fun M : Matrix (Fin W) (Fin W) ℂ ↦ M i j)
      (principalMinor_inv_exterior_submatrix T a hT hH b c)
    change (principalMinor T a)⁻¹ (exteriorBlockInMinor a (b,i)) (exteriorBlockInMinor a (c,j)) =
      (deletedBlockGreen T a.1 b c + exteriorToShortened T a b *
        shortenedBlockSchurInverse T a * shortenedToExterior T a c) i j at h
    rw [h]
    simp only [minorGreenExteriorFactor,minorGreenLeftFactor,minorGreenRightFactor,exteriorBlockInMinor_block,
      dite_eq_left (show b.val≠a.1 ∧ c.val≠a.1 from ⟨b.property,c.property⟩),dite_eq_right b.property,dite_eq_right c.property,Subtype.coe_eta]
    refine (scalarSquarePower_le_squareMassPower hp.le _ i j).trans ((squareMassPower_add_le hp hp' _ _).trans ?_)
    refine add_le_add le_rfl ((squareMassPower_mul_le hp.le _ _).trans ?_)
    exact (mul_le_mul_left (squareMassPower_mul_le hp.le _ _) _).trans_eq (by ac_rfl)

end NHBandPoisson
