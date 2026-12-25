module

public import NHBandPoisson.BoxIntervalGreenLocality

/-! Rotated principal arcs, including arcs that cross the original
index seam, have the open law and the diagonal locality estimate. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {W ℓ r m : ℕ}

def ringArcSiteEmbedding (W : ℕ) [NeZero ℓ] (s : Fin ℓ) (h : r≤ℓ) : Site W r ↪ Site W ℓ :=
  (boxIntervalSiteEmbedding W 0 (by simpa using h)).trans (ringBlockRotation W s).toEmbedding

theorem measurePreserving_ringArcRestriction (W : ℕ) [NeZero ℓ] (s : Fin ℓ) (h : r<ℓ) :
    let e := ringArcSiteEmbedding W s h.le
    MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) (matrixLaw W ℓ) (openMatrixLaw W r) := by
  let E := boxIntervalSiteEmbedding W 0 (by simpa using h.le : 0+r≤ℓ)
  let T := ringBlockRotation W s
  have h₁ : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix T T) (matrixLaw W ℓ) (matrixLaw W ℓ) :=
    ⟨(continuous_id.matrix_submatrix T T).measurable,matrixLaw_map_blockRotation W s⟩
  have h₂ : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix E E) (matrixLaw W ℓ) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix E E).measurable,matrixLaw_map_boxInterval W 0 _ h⟩
  exact h₂.comp h₁

theorem adjacent_arcExterior_boundary [NeZero ℓ] (s : Fin ℓ) (h : r≤ℓ)
    (u : Site W r) (v : RestrictionExterior (ringArcSiteEmbedding W s h))
    (huv : Adjacent (ringArcSiteEmbedding W s h u).1 v.val.1) :
    u∈intervalBoundarySites W r := by
  let E := boxIntervalSiteEmbedding W 0 (by simpa using h : 0+r≤ℓ)
  let T := ringBlockRotation W s
  let v₀ : RestrictionExterior E := ⟨T.symm v.val,by
    rintro ⟨j,hj⟩
    apply v.property
    refine ⟨j,?_⟩
    change T (E j)=v.val
    rw [hj,T.apply_symm_apply]⟩
  have he : T v₀.val=v.val := T.apply_symm_apply _
  rw [← he] at huv
  have h₀ : Adjacent (E u).1 v₀.val.1 := (adjacent_rotate_iff s _ _).mp huv
  exact adjacent_intervalExterior_boundary 0 _ u v₀ h₀

theorem lintegral_ringArcGreenDiagonal_norm_le (hW : 0<W) (z : ℂ)
    (s : Fin (m+3)) (hr : r<m+3) (x : Site W r) (D : ℕ)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0≤c)
    {K : Set ℂ} (hz : z∈K) (hDecay : GaussianBoxBlockDecay W K q C c)
    (hD : D≤blockDistanceToIntervalEnds x.1) :
    (∫⁻ A, ENNReal.ofReal ‖boxIntervalGreenDifference (ringArcSiteEmbedding W s hr.le) z x x A‖
      ∂matrixLaw W (m+3))≤ENNReal.ofReal (1440*(max 1 C)^2*(W:ℝ)^39*Real.exp (-(c/9)*D/W)) := by
  let e := ringArcSiteEmbedding W s hr.le
  have hMap := measurePreserving_ringArcRestriction W s hr
  have hDet : ∀ᵐ A ∂matrixLaw W (m+3), (shiftedBandMatrix A z).det≠0 ∧
      ((shiftedBandMatrix A z).submatrix e e).det≠0 := by
    filter_upwards [ae_ring_det_shift_submatrix_ne_zero hW (Function.Embedding.refl (Site W (m+3))) z,
      ae_ring_det_shift_submatrix_ne_zero hW e z] with A h1 h2
    exact ⟨h1,by rw [submatrix_shiftedBandMatrix]; exact h2⟩
  have hNear (u : Site W r) (v : RestrictionExterior e) (huv : Adjacent (e u).1 v.val.1) :
      D≤openBlockDistance x.1 u.1 := hD.trans (blockDistanceToIntervalEnds_le x u (adjacent_arcExterior_boundary s hr.le u v huv))
  have hSize : (restrictionCrossingPairs Adjacent e).card≤6*W^2 :=
    card_restrictionCrossingPairs_le Adjacent e (adjacent_arcExterior_boundary s hr.le) card_ring_minorBlockNeighbors_le_two
  have hSmall := lintegral_boxIntervalGreenDifference_le Adjacent hW z e x x D hNear hSize
    hq (by linarith) hC hc hMap (ae_ringMatrixLaw_supported W (m+3)) hDet (hDecay.1 z hz r)
    (fun b d ↦ (hDecay.2 z hz m b d).trans (blockMomentEnvelope_le_prefactor hC.le hc))
  have hFull := (lintegral_boxGreenEntry_le_blockMoment (matrixLaw W (m+3)) z (e x) (e x)
    (by norm_num : (0:ℝ)≤3/4)).trans ((ringBoxResolventBlockMoment_diag_le hW (e x).1 z
      (by norm_num) (by norm_num)).trans (gaussianDiagonalInverseBound_threeQuarters_le hW))
  exact lintegral_boxIntervalGreenDifference_norm_le _ hW e z x D hq hq' hc hSmall
    (lintegral_boxIntervalGreenDifference_threeQuarters_le _ hW e z x hMap hFull)

end NHBandPoisson
