module

public import NHBandPoisson.OpenGapDiagonalMoment
public import NHBandPoisson.EntryMarginals
public import NHBandPoisson.OpenJoiningLaw

/-! A dense principal submatrix has independent entries with the
variance parameter of the original box. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

theorem measurePreserving_denseBoxLaw_submatrix {w d ℓ d' ℓ' : ℕ}
    (e : Site d' ℓ' ↪ Site d ℓ) :
    MeasurePreserving (fun A : BandMatrix d ℓ ↦ A.submatrix e e) (denseBoxLaw w d ℓ) (denseBoxLaw w d' ℓ') := by
  let E : SupportedBoxEntry (fullBoxSupport d' ℓ') ↪ SupportedBoxEntry (fullBoxSupport d ℓ) :=
    ⟨fun i ↦ ⟨(e i.val.1,e i.val.2),trivial⟩,fun _ _ h ↦
      Subtype.ext ((e.prodMap e).injective (congrArg Subtype.val h))⟩
  let T (A : BandMatrix d ℓ) := A.submatrix e e
  let R (x : SupportedBoxEntry (fullBoxSupport d ℓ) → ℂ) (j : SupportedBoxEntry (fullBoxSupport d' ℓ')) :=
    x (E j)
  have hT : Measurable T := (continuous_id.matrix_submatrix e e).measurable
  have hR := measurePreserving_pi_restrict_embedding E (entryLaw w)
  refine ⟨hT,?_⟩
  change ((Measure.pi (fun _ : SupportedBoxEntry (fullBoxSupport d ℓ) ↦ entryLaw w)).map assembleDenseBox).map T = _
  have he : T ∘ assembleDenseBox = assembleDenseBox ∘ R := rfl
  rw [Measure.map_map hT (continuous_assembleDenseBox d ℓ).measurable,he,
    ← Measure.map_map (continuous_assembleDenseBox d' ℓ').measurable hR.measurable,hR.map_eq]
  rfl

theorem lintegral_densePrincipalInverseSquareMoment_le {w W : ℕ} (hw : 0<w)
    {I : Type*} [Fintype I] [DecidableEq I] (e : I ↪ Fin W)
    (M : Matrix I I ℂ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫⁻ Y, squareMassPower p (M+(extractBlock Y 0 0).submatrix e e)⁻¹ ∂denseBoxLaw w W 1) ≤
      gaussianDiagonalInverseBound w (Fintype.card I) p := by
  let k := Fintype.card I
  let u : Fin k ≃ I := (Fintype.equivFin I).symm
  let v := u.toEmbedding.trans e
  let E : Site k 1 ↪ Site W 1 :=
    ((oneBlockSiteEquiv k).symm.toEmbedding.trans v).trans (oneBlockSiteEquiv W).toEmbedding
  let N : Matrix (Fin k) (Fin k) ℂ := M.submatrix u u
  let G (Y : BandMatrix k 1) := squareMassPower p (N+extractBlock Y 0 0)⁻¹
  have hG : Measurable G := (measurable_squareMassPower p).comp
    (measurable_complexMatrixInverse.comp ((measurable_extractBlock k (0 : Fin 1) 0).const_add N))
  have hY (Y : BandMatrix W 1) :
      (M+(extractBlock Y 0 0).submatrix e e).submatrix u u=N+extractBlock (Y.submatrix E E) 0 0 := by
    ext i j
    rfl
  have hF (Y : BandMatrix W 1) :
      squareMassPower p (M+(extractBlock Y 0 0).submatrix e e)⁻¹ = G (Y.submatrix E E) := by
    unfold G squareMassPower
    rw [← hY,Matrix.inv_submatrix_equiv,matrixSquareMass_submatrix_equiv]
  calc
    _ = ∫⁻ Y, G (Y.submatrix E E) ∂denseBoxLaw w W 1 := lintegral_congr hF
    _ = ∫⁻ Y, G Y ∂denseBoxLaw w k 1 := (measurePreserving_denseBoxLaw_submatrix E).lintegral_comp hG
    _ ≤ _ := lintegral_denseDiagonalInverseBlock_le hw N hp hp'

end NHBandPoisson
