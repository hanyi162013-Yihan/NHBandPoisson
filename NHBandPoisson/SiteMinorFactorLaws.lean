module

public import NHBandPoisson.SiteMinorEntryBound
public import NHBandPoisson.FractionalMomentMonotonicity

/-! Measurability and exterior dependence of the factors in the
single-site Green entry bound. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem measurable_minorGreenExteriorFactor (a : Site W ℓ) (x y : DeletedSite a)
    (z : ℂ) (p : ℝ) :
    Measurable (fun A : BandMatrix W ℓ ↦ minorGreenExteriorFactor p (shiftedBandMatrix A z) a x y) := by
  by_cases h : x.val.1≠a.1 ∧ y.val.1≠a.1
  · simp only [minorGreenExteriorFactor,dite_eq_left h]
    exact (measurable_squareMassPower p).comp (measurable_deletedBlockGreen z a.1 ⟨_,h.1⟩ ⟨_,h.2⟩)
  · simp only [minorGreenExteriorFactor,dite_eq_right h]
    exact measurable_const

theorem measurable_deletedBlockInverse (z : ℂ) (a : Fin ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ (deletedBlockMatrix (shiftedBandMatrix A z) a)⁻¹) :=
  measurable_complexMatrixInverse.comp ((continuous_id.matrix_submatrix (deletedBlockSiteEmbedding W a)
    (deletedBlockSiteEmbedding W a)).measurable.comp (continuous_shiftedBandMatrix z).measurable)

theorem measurable_exteriorToShortened (a : Site W ℓ) (b : DeletedBlock a.1) (z : ℂ) :
    Measurable (fun A : BandMatrix W ℓ ↦ exteriorToShortened (shiftedBandMatrix A z) a b) := by
  simp_rw [exteriorToShortened_eq_submatrix]
  have hC : Measurable (fun A : BandMatrix W ℓ ↦ shortenedBlockCol (shiftedBandMatrix A z) a) :=
    (continuous_id.matrix_submatrix (deletedBlockSiteEmbedding W a.1) (shortenedBlockSite a)).measurable.comp
      (continuous_shiftedBandMatrix z).measurable
  exact (continuous_id.matrix_submatrix (fun i : Fin W ↦ (b,i)) id).measurable.comp
    (measurable_matrixMul_complex (measurable_deletedBlockInverse z a.1) hC)

theorem measurable_shortenedToExterior (a : Site W ℓ) (b : DeletedBlock a.1) (z : ℂ) :
    Measurable (fun A : BandMatrix W ℓ ↦ shortenedToExterior (shiftedBandMatrix A z) a b) := by
  simp_rw [shortenedToExterior_eq_submatrix]
  have hR : Measurable (fun A : BandMatrix W ℓ ↦ shortenedBlockRow (shiftedBandMatrix A z) a) :=
    (continuous_id.matrix_submatrix (shortenedBlockSite a) (deletedBlockSiteEmbedding W a.1)).measurable.comp
      (continuous_shiftedBandMatrix z).measurable
  exact (continuous_id.matrix_submatrix id (fun i : Fin W ↦ (b,i))).measurable.comp
    (measurable_matrixMul_complex hR (measurable_deletedBlockInverse z a.1))

theorem measurable_minorGreenLeftFactor (a : Site W ℓ) (x : DeletedSite a) (z : ℂ) (p : ℝ) :
    Measurable (fun A : BandMatrix W ℓ ↦ minorGreenLeftFactor p (shiftedBandMatrix A z) a x) := by
  by_cases h : x.val.1=a.1
  · simp only [minorGreenLeftFactor,dite_eq_left h]
    exact measurable_const
  · simp only [minorGreenLeftFactor,dite_eq_right h]
    exact (measurable_squareMassPower p).comp (measurable_exteriorToShortened a ⟨_,h⟩ z)

theorem measurable_minorGreenRightFactor (a : Site W ℓ) (x : DeletedSite a) (z : ℂ) (p : ℝ) :
    Measurable (fun A : BandMatrix W ℓ ↦ minorGreenRightFactor p (shiftedBandMatrix A z) a x) := by
  by_cases h : x.val.1=a.1
  · simp only [minorGreenRightFactor,dite_eq_left h]
    exact measurable_const
  · simp only [minorGreenRightFactor,dite_eq_right h]
    exact (measurable_squareMassPower p).comp (measurable_shortenedToExterior a ⟨_,h⟩ z)

theorem minorGreenLeftFactor_eq_of_exterior {A B : BandMatrix W ℓ} {a : Site W ℓ}
    (h : blockExteriorEq a.1 A B) (x : DeletedSite a) (z : ℂ) (p : ℝ) :
    minorGreenLeftFactor p (shiftedBandMatrix A z) a x =
      minorGreenLeftFactor p (shiftedBandMatrix B z) a x := by
  by_cases hx : x.val.1=a.1
  · simp only [minorGreenLeftFactor,dite_eq_left hx]
  · simp only [minorGreenLeftFactor,dite_eq_right hx,exteriorToShortened,shortenedJoiningCol_shifted]
    apply congrArg (squareMassPower p)
    apply Finset.sum_congr rfl
    intro u _
    rw [deletedBlockGreen_eq_of_bondExterior h (Or.inr rfl) z ⟨_,hx⟩ u]
    have hC : shortenedJoiningCol A a u=shortenedJoiningCol B a u := by
      ext i j
      exact h (u.val,i) (a.1,j.val) (Or.inl u.property)
    rw [hC]

theorem minorGreenRightFactor_eq_of_exterior {A B : BandMatrix W ℓ} {a : Site W ℓ}
    (h : blockExteriorEq a.1 A B) (x : DeletedSite a) (z : ℂ) (p : ℝ) :
    minorGreenRightFactor p (shiftedBandMatrix A z) a x =
      minorGreenRightFactor p (shiftedBandMatrix B z) a x := by
  by_cases hx : x.val.1=a.1
  · simp only [minorGreenRightFactor,dite_eq_left hx]
  · simp only [minorGreenRightFactor,dite_eq_right hx,shortenedToExterior,shortenedJoiningRow_shifted]
    apply congrArg (squareMassPower p)
    apply Finset.sum_congr rfl
    intro u _
    rw [deletedBlockGreen_eq_of_bondExterior h (Or.inr rfl) z u ⟨_,hx⟩]
    have hR : shortenedJoiningRow A a u=shortenedJoiningRow B a u := by
      ext i j
      exact h (a.1,i.val) (u.val,j) (Or.inr u.property)
    rw [hR]

theorem minorGreenLeftFactor_root (T : BandMatrix W ℓ) (a : Site W ℓ) (x : DeletedSite a) (q : ℝ) :
    (minorGreenLeftFactor q T a x)^(1/2 : ℝ) = minorGreenLeftFactor (q/2) T a x := by
  by_cases hx : x.val.1=a.1
  · simp only [minorGreenLeftFactor,dite_eq_left hx,ENNReal.one_rpow]
  · simp only [minorGreenLeftFactor,dite_eq_right hx,squareMassPower_rpow _ q (by norm_num : (0:ℝ)≤1/2),
      mul_one_div]

theorem minorGreenRightFactor_root (T : BandMatrix W ℓ) (a : Site W ℓ) (x : DeletedSite a) (q : ℝ) :
    (minorGreenRightFactor q T a x)^(1/2 : ℝ) = minorGreenRightFactor (q/2) T a x := by
  by_cases hx : x.val.1=a.1
  · simp only [minorGreenRightFactor,dite_eq_left hx,ENNReal.one_rpow]
  · simp only [minorGreenRightFactor,dite_eq_right hx,squareMassPower_rpow _ q (by norm_num : (0:ℝ)≤1/2),
      mul_one_div]

theorem minorGreenExteriorFactor_root (T : BandMatrix W ℓ) (a : Site W ℓ) (x y : DeletedSite a) (q : ℝ) :
    (minorGreenExteriorFactor q T a x y)^(1/2 : ℝ) = minorGreenExteriorFactor (q/2) T a x y := by
  by_cases h : x.val.1≠a.1 ∧ y.val.1≠a.1
  · simp only [minorGreenExteriorFactor,dite_eq_left h,
      squareMassPower_rpow _ q (by norm_num : (0:ℝ)≤1/2),mul_one_div]
  · simp only [minorGreenExteriorFactor,dite_eq_right h,ENNReal.zero_rpow_of_pos
      (by norm_num : (0:ℝ)<1/2)]

end NHBandPoisson
