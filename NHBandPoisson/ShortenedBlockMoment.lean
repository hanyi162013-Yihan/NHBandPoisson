module

public import NHBandPoisson.SiteMinorBlockSchur
public import NHBandPoisson.DenseBoxMarginals
public import NHBandPoisson.BoxDiagonalSchurMoment

/-! Gaussian averaging of the shortened diagonal block of a single-site minor. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem measurable_shortenedBlockSchurInverse (a : Site W ℓ) :
    Measurable (fun T : BandMatrix W ℓ ↦ shortenedBlockSchurInverse T a) := by
  apply measurable_complexMatrixInverse.comp
  apply Measurable.of_eval_matrix
  intro i j
  have hD : Measurable (fun T : BandMatrix W ℓ ↦ shortenedDiagonalBlock T a) :=
    (continuous_id.matrix_submatrix (shortenedBlockSite a) (shortenedBlockSite a)).measurable
  exact ((measurable_shortenedBlockSchurShift a).eval_matrix (i := i) (j := j)).add
    (hD.eval_matrix (i := i) (j := j))

theorem lintegral_shortenedBlockSchurInverse_weighted_le (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0<W) (a : Site W ℓ) (hP : ∀ i j : Fin W, P ((a.1,i),(a.1,j))) (z : ℂ)
    {p : ℝ} (hp : 0<p) (hp' : p<1)
    (g : BandMatrix W ℓ → ℝ≥0∞) (hg : Measurable g)
    (hgExt : ∀ A B, blockExteriorEq a.1 A B → g A=g B) :
    (∫⁻ A, squareMassPower p (shortenedBlockSchurInverse (shiftedBandMatrix A z) a)*g A ∂supportedBoxLaw P) ≤
      gaussianDiagonalInverseBound W W p*∫⁻ A, g A ∂supportedBoxLaw P := by
  let E := boxBondEntryEmbedding P a.1 a.1 hP
  let e : ShortenedBlock a ↪ Fin W := Function.Embedding.subtype _
  let Z : Matrix (ShortenedBlock a) (ShortenedBlock a) ℂ := z • 1
  let T (A : BandMatrix W ℓ) := shortenedBlockSchurShift (shiftedBandMatrix A z) a - Z
  let F (A : BandMatrix W ℓ) := squareMassPower p (shortenedBlockSchurInverse (shiftedBandMatrix A z) a)
  have hF : Measurable F := (measurable_squareMassPower p).comp
    ((measurable_shortenedBlockSchurInverse a).comp (continuous_shiftedBandMatrix z).measurable)
  let ν := Measure.pi (fun _ : SupportedBoxEntry (fullBoxSupport W 1) ↦ entryLaw W)
  have hD : MeasurePreserving assembleDenseBox ν (denseBoxLaw W W 1) :=
    ⟨(continuous_assembleDenseBox W 1).measurable,rfl⟩
  let R (d : SupportedBoxEntry (fullBoxSupport W 1) → ℂ) (x : EntryEmbeddingExterior E → ℂ) :=
    assembleSupportedBox P ((entrySplitEmbedding E).symm (d,x))
  have hB (x : EntryEmbeddingExterior E → ℂ) :
      (∫⁻ d, F (R d x) ∂ν)≤gaussianDiagonalInverseBound W W p := by
    let M := T (R (fun _ ↦ 0) x)
    let H (Y : BandMatrix W 1) := squareMassPower p (M+(extractBlock Y 0 0).submatrix e e)⁻¹
    have hSub : Measurable (fun Y : BandMatrix W 1 ↦ (extractBlock Y 0 0).submatrix e e) :=
      (continuous_id.matrix_submatrix (fun j : ShortenedBlock a ↦ ((0 : Fin 1),e j))
        (fun j : ShortenedBlock a ↦ ((0 : Fin 1),e j))).measurable
    have hH : Measurable H := (measurable_squareMassPower p).comp
      (measurable_complexMatrixInverse.comp (hSub.const_add M))
    calc
      _ = ∫⁻ d, H (assembleDenseBox d) ∂ν := by
        apply lintegral_congr
        intro d
        have hT' : T (R d x)=M := by
          unfold T M
          rw [shortenedBlockSchurShift_eq_of_exterior
            (blockExteriorEq_shifted (boxBondEntryEmbedding_exteriorEq P a.1 a.1 hP d (fun _ ↦ 0) x) z)]
        have hR : extractBlock (R d x) a.1 a.1 = extractBlock (assembleDenseBox d) 0 0 :=
          extractBlock_assembleSupportedBox_split P a.1 a.1 hP d x
        have hG : shortenedDiagonalBlock (shiftedBandMatrix (R d x) z) a =
            (extractBlock (R d x) a.1 a.1).submatrix e e - Z :=
          submatrix_shiftedBandMatrix (R d x) z (shortenedBlockSite a)
        unfold F H shortenedBlockSchurInverse
        rw [hG]
        have hEq : shortenedBlockSchurShift (shiftedBandMatrix (R d x) z) a +
            ((extractBlock (R d x) a.1 a.1).submatrix e e - Z) =
            T (R d x) + (extractBlock (R d x) a.1 a.1).submatrix e e := by unfold T; abel
        rw [hEq,hT',hR]
      _ = ∫⁻ Y, H Y ∂denseBoxLaw W W 1 := hD.lintegral_comp hH
      _ ≤ _ := (lintegral_densePrincipalInverseSquareMoment_le hW e M hp hp').trans (by
        unfold gaussianDiagonalInverseBound
        have he : Fintype.card (ShortenedBlock a) ≤ W := by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e
        exact mul_le_mul_left (by exact_mod_cast he) _)
  change (∫⁻ A, F A*g A ∂supportedBoxLaw P)≤_
  unfold supportedBoxLaw
  rw [lintegral_map (show Measurable (fun A ↦ F A*g A) from hF.mul hg)
      (continuous_assembleSupportedBox P).measurable,
    lintegral_map hg (continuous_assembleSupportedBox P).measurable]
  exact lintegral_entrySplit_weighted_le E (entryLaw W) _
    (F ∘ assembleSupportedBox P) (g ∘ assembleSupportedBox P)
    (hF.comp (continuous_assembleSupportedBox P).measurable)
    (hg.comp (continuous_assembleSupportedBox P).measurable) hB
    (fun d d' x ↦ hgExt _ _ (boxBondEntryEmbedding_exteriorEq P a.1 a.1 hP d d' x))

theorem lintegral_shortenedBlockSchurInverse_le (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0<W) (a : Site W ℓ) (hP : ∀ i j : Fin W, P ((a.1,i),(a.1,j))) (z : ℂ)
    {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (∫⁻ A, squareMassPower p (shortenedBlockSchurInverse (shiftedBandMatrix A z) a) ∂supportedBoxLaw P) ≤
      gaussianDiagonalInverseBound W W p := by
  have : IsProbabilityMeasure (supportedBoxLaw P) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_assembleSupportedBox P).measurable.aemeasurable).mpr inferInstance
  simpa only [mul_one,one_mul,lintegral_const,measure_univ] using
    lintegral_shortenedBlockSchurInverse_weighted_le P hW a hP z hp hp' (fun _ ↦ 1)
      measurable_const (fun _ _ _ ↦ rfl)

end NHBandPoisson
