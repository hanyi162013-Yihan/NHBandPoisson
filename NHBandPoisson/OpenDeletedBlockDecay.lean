module

public import NHBandPoisson.UniformBlockSpatialDecay
public import NHBandPoisson.SiteMinorGreenBlocks
public import NHBandPoisson.FractionalBlockProducts

/-! Exponential decay in the complement of a deleted open-chain block. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem measurable_deletedBlockGreen (z : ℂ) (a : Fin ℓ) (b c : DeletedBlock a) :
    Measurable (fun A : BandMatrix W ℓ ↦ deletedBlockGreen (shiftedBandMatrix A z) a b c) :=
  (continuous_id.matrix_submatrix (fun i : Fin W ↦ (b,i))
    (fun j : Fin W ↦ (c,j))).measurable.comp (measurable_complexMatrixInverse.comp
      ((continuous_id.matrix_submatrix (deletedBlockSiteEmbedding W a)
        (deletedBlockSiteEmbedding W a)).measurable.comp (continuous_shiftedBandMatrix z).measurable))

theorem measurable_openLeftMatrix (W : ℕ) (a : Fin ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ openLeftMatrix A a) :=
  (continuous_id.matrix_submatrix (openLeftSite W a) (openLeftSite W a)).measurable

theorem measurable_openRightMatrix (W : ℕ) (a : Fin ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ openRightMatrix A a) :=
  (continuous_id.matrix_submatrix (openRightSite W a) (openRightSite W a)).measurable

theorem deletedBlockGreen_open_left {T : BandMatrix W ℓ} {a : Fin ℓ}
    (hA : openPathSupportedMatrix T) (hD : (deletedBlockMatrix T a).det ≠ 0)
    (hR : (openRightMatrix T a).det ≠ 0) (b c : Fin a.val) :
    deletedBlockGreen T a (openLeftDeletedBlock a b) (openLeftDeletedBlock a c) =
      extractBlock (openLeftMatrix T a)⁻¹ b c := by
  ext i j
  exact congrArg (fun M : Matrix (Site W a.val ⊕ Site W (openRightLength a))
    (Site W a.val ⊕ Site W (openRightLength a)) ℂ ↦ M (.inl (b,i)) (.inl (c,j)))
    (openDeletedBlockMatrix_inv_reindex T a hA hD hR)

theorem deletedBlockGreen_open_right {T : BandMatrix W ℓ} {a : Fin ℓ}
    (hA : openPathSupportedMatrix T) (hD : (deletedBlockMatrix T a).det ≠ 0)
    (hR : (openRightMatrix T a).det ≠ 0) (b c : Fin (openRightLength a)) :
    deletedBlockGreen T a (openRightDeletedBlock a b) (openRightDeletedBlock a c) =
      extractBlock (openRightMatrix T a)⁻¹ b c := by
  ext i j
  exact congrArg (fun M : Matrix (Site W a.val ⊕ Site W (openRightLength a))
    (Site W a.val ⊕ Site W (openRightLength a)) ℂ ↦ M (.inr (b,i)) (.inr (c,j)))
    (openDeletedBlockMatrix_inv_reindex T a hA hD hR)

theorem deletedBlockGreen_open_left_right {T : BandMatrix W ℓ} {a : Fin ℓ}
    (hA : openPathSupportedMatrix T) (hD : (deletedBlockMatrix T a).det ≠ 0)
    (hR : (openRightMatrix T a).det ≠ 0) (b : Fin a.val) (c : Fin (openRightLength a)) :
    deletedBlockGreen T a (openLeftDeletedBlock a b) (openRightDeletedBlock a c) = 0 := by
  ext i j
  exact congrArg (fun M : Matrix (Site W a.val ⊕ Site W (openRightLength a))
    (Site W a.val ⊕ Site W (openRightLength a)) ℂ ↦ M (.inl (b,i)) (.inr (c,j)))
    (openDeletedBlockMatrix_inv_reindex T a hA hD hR)

theorem deletedBlockGreen_open_right_left {T : BandMatrix W ℓ} {a : Fin ℓ}
    (hA : openPathSupportedMatrix T) (hD : (deletedBlockMatrix T a).det ≠ 0)
    (hR : (openRightMatrix T a).det ≠ 0) (b : Fin (openRightLength a)) (c : Fin a.val) :
    deletedBlockGreen T a (openRightDeletedBlock a b) (openLeftDeletedBlock a c) = 0 := by
  ext i j
  exact congrArg (fun M : Matrix (Site W a.val ⊕ Site W (openRightLength a))
    (Site W a.val ⊕ Site W (openRightLength a)) ℂ ↦ M (.inr (b,i)) (.inl (c,j)))
    (openDeletedBlockMatrix_inv_reindex T a hA hD hR)

theorem lintegral_openDeletedBlockGreen_le {K : Set ℂ} {p C c : ℝ}
    (hW : 0 < W) (hp : 0 < p) (hDecay : GaussianBoxBlockDecay W K p C c)
    (z : ℂ) (hz : z ∈ K) (a : Fin ℓ) (b d : DeletedBlock a) :
    (∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a b d) ∂openMatrixLaw W ℓ) ≤
      blockMomentEnvelope W C c (openBlockDistance b.val d.val) := by
  let μ := openMatrixLaw W ℓ
  have hData : ∀ᵐ A ∂μ, openPathSupportedMatrix (shiftedBandMatrix A z) ∧
      (deletedBlockMatrix (shiftedBandMatrix A z) a).det ≠ 0 ∧
      (openRightMatrix (shiftedBandMatrix A z) a).det ≠ 0 := by
    filter_upwards [ae_openMatrixLaw_supported W ℓ,ae_open_deletedBlock_det_ne_zero hW z a,
      ae_open_det_shift_submatrix_ne_zero hW (openRightSite W a) z] with A h1 h2 h3
    exact ⟨openPathSupportedMatrix_shift A h1 z,h2.2,by
      change ((shiftedBandMatrix A z).submatrix (openRightSite W a) (openRightSite W a)).det ≠ 0
      rwa [submatrix_shiftedBandMatrix]⟩
  obtain ⟨i,rfl⟩ := (openDeletedBlockIndexEquiv a).surjective b
  obtain ⟨j,rfl⟩ := (openDeletedBlockIndexEquiv a).surjective d
  rcases i with i | i <;> rcases j with j | j
  · let F (A : BandMatrix W a.val) := squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ i j)
    have hF : Measurable F := measurable_boxResolventBlockFactor W i j z p
    have hM : MeasurePreserving (fun A : BandMatrix W ℓ ↦ openLeftMatrix A a) μ (openMatrixLaw W a.val) :=
      ⟨measurable_openLeftMatrix W a,openMatrixLaw_map_boxInterval W 0
        (by have := a.isLt; omega : 0+a.val ≤ ℓ)⟩
    calc
      _ = ∫⁻ A, F (openLeftMatrix A a) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hData] with A hA
        change squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a
          (openLeftDeletedBlock a i) (openLeftDeletedBlock a j)) = F (openLeftMatrix A a)
        rw [deletedBlockGreen_open_left hA.1 hA.2.1 hA.2.2]
        have h := submatrix_shiftedBandMatrix A z (openLeftSite W a)
        change openLeftMatrix (shiftedBandMatrix A z) a = shiftedBandMatrix (openLeftMatrix A a) z at h
        rw [h]
      _ = boxResolventBlockMoment (openMatrixLaw W a.val) i j z p := hM.lintegral_comp hF
      _ ≤ _ := by
        change _ ≤ blockMomentEnvelope W C c (openBlockDistance (openLeftBlock a i) (openLeftBlock a j))
        simpa only [openBlockDistance,openLeftBlock_val] using hDecay.1 z hz a.val i j
  · have h0 : (∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a
        (openLeftDeletedBlock a i) (openRightDeletedBlock a j)) ∂μ) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [hData] with A hA
      rw [deletedBlockGreen_open_left_right hA.1 hA.2.1 hA.2.2, squareMassPower_eq_zero_of_zero p hp]
    change (∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a
      (openLeftDeletedBlock a i) (openRightDeletedBlock a j)) ∂μ) ≤ _
    rw [h0]
    exact zero_le
  · have h0 : (∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a
        (openRightDeletedBlock a i) (openLeftDeletedBlock a j)) ∂μ) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [hData] with A hA
      rw [deletedBlockGreen_open_right_left hA.1 hA.2.1 hA.2.2, squareMassPower_eq_zero_of_zero p hp]
    change (∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a
      (openRightDeletedBlock a i) (openLeftDeletedBlock a j)) ∂μ) ≤ _
    rw [h0]
    exact zero_le
  · let F (A : BandMatrix W (openRightLength a)) := squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ i j)
    have hF : Measurable F := measurable_boxResolventBlockFactor W i j z p
    have hM : MeasurePreserving (fun A : BandMatrix W ℓ ↦ openRightMatrix A a) μ
        (openMatrixLaw W (openRightLength a)) :=
      ⟨measurable_openRightMatrix W a,openMatrixLaw_map_boxInterval W (a.val+1) (openRightBound a)⟩
    calc
      _ = ∫⁻ A, F (openRightMatrix A a) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hData] with A hA
        change squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a
          (openRightDeletedBlock a i) (openRightDeletedBlock a j)) = F (openRightMatrix A a)
        rw [deletedBlockGreen_open_right hA.1 hA.2.1 hA.2.2]
        have h := submatrix_shiftedBandMatrix A z (openRightSite W a)
        change openRightMatrix (shiftedBandMatrix A z) a = shiftedBandMatrix (openRightMatrix A a) z at h
        rw [h]
      _ = boxResolventBlockMoment (openMatrixLaw W (openRightLength a)) i j z p := hM.lintegral_comp hF
      _ ≤ _ := by
        have he : openBlockDistance (openRightBlock a i) (openRightBlock a j) = openBlockDistance i j := by
          simp only [openBlockDistance,openRightBlock_val,Nat.add_sub_add_left]
        change _ ≤ blockMomentEnvelope W C c (openBlockDistance (openRightBlock a i) (openRightBlock a j))
        rw [he]
        exact hDecay.1 z hz _ i j

end NHBandPoisson
