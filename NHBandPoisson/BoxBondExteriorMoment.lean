module

public import NHBandPoisson.BoxDiagonalSchurMoment

/-! A joining bond is independent of any observable determined by the
complementary entries. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem lintegral_supportedBoxBond_weighted_le (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0<W) (a b : Fin ℓ) (hP : ∀ i j : Fin W, P ((a,i),(b,j)))
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) (g : BandMatrix W ℓ → ℝ≥0∞) (hg : Measurable g)
    (hgExt : ∀ A B, bondExteriorEq a b A B → g A=g B) :
    (∫⁻ A, squareMassPower p (extractBlock A a b)*g A ∂supportedBoxLaw P) ≤
      ENNReal.ofReal (2*(W : ℝ))*∫⁻ A, g A ∂supportedBoxLaw P := by
  let E := boxBondEntryEmbedding P a b hP
  let F (A : BandMatrix W ℓ) := squareMassPower p (extractBlock A a b)
  have hF : Measurable F := (measurable_squareMassPower p).comp (measurable_extractBlock W a b)
  let ν := Measure.pi (fun _ : SupportedBoxEntry (fullBoxSupport W 1) ↦ entryLaw W)
  let H (Y : BandMatrix W 1) := squareMassPower p (extractBlock Y 0 0)
  have hH : Measurable H := (measurable_squareMassPower p).comp (measurable_extractBlock W (0 : Fin 1) 0)
  have hD : MeasurePreserving assembleDenseBox ν (denseBoxLaw W W 1) :=
    ⟨(continuous_assembleDenseBox W 1).measurable,rfl⟩
  let R (d : SupportedBoxEntry (fullBoxSupport W 1) → ℂ) (x : EntryEmbeddingExterior E → ℂ) :=
    assembleSupportedBox P ((entrySplitEmbedding E).symm (d,x))
  have hB (x : EntryEmbeddingExterior E → ℂ) : (∫⁻ d, F (R d x) ∂ν)≤ENNReal.ofReal (2*(W : ℝ)) := by
    calc
      _ = ∫⁻ d, H (assembleDenseBox d) ∂ν :=
        lintegral_congr fun d ↦ congrArg (squareMassPower p)
          (extractBlock_assembleSupportedBox_split P a b hP d x)
      _ = ∫⁻ Y, H Y ∂denseBoxLaw W W 1 := hD.lintegral_comp hH
      _ ≤ _ := by
        unfold H squareMassPower
        simp_rw [matrixSquareMass_extractBlock_single]
        exact lintegral_denseJoiningBond_le hW hp hp'
  change (∫⁻ A, F A*g A ∂supportedBoxLaw P) ≤ _
  unfold supportedBoxLaw
  rw [lintegral_map (show Measurable (fun A ↦ F A*g A) from hF.mul hg)
      (continuous_assembleSupportedBox P).measurable,
    lintegral_map hg (continuous_assembleSupportedBox P).measurable]
  exact lintegral_entrySplit_weighted_le E (entryLaw W) _
    (F ∘ assembleSupportedBox P) (g ∘ assembleSupportedBox P)
    (hF.comp (continuous_assembleSupportedBox P).measurable)
    (hg.comp (continuous_assembleSupportedBox P).measurable) hB
    (fun d d' x ↦ hgExt _ _ (boxBondEntryEmbedding_exteriorEq P a b hP d d' x))

theorem lintegral_openBoxBond_weighted_le (hW : 0<W) {a b : Fin ℓ} (h : OpenAdjacent a b)
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) (g : BandMatrix W ℓ → ℝ≥0∞) (hg : Measurable g)
    (hgExt : ∀ A B, bondExteriorEq a b A B → g A=g B) :
    (∫⁻ A, squareMassPower p (extractBlock A a b)*g A ∂openMatrixLaw W ℓ) ≤
      ENNReal.ofReal (2*(W : ℝ))*∫⁻ A, g A ∂openMatrixLaw W ℓ :=
  lintegral_supportedBoxBond_weighted_le (fun v ↦ OpenAdjacent v.1.1 v.2.1)
    hW a b (fun _ _ ↦ h) hp hp' g hg hgExt

theorem lintegral_ringBoxBond_weighted_le (hW : 0<W) {a b : Fin ℓ} (h : Adjacent a b)
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) (g : BandMatrix W ℓ → ℝ≥0∞) (hg : Measurable g)
    (hgExt : ∀ A B, bondExteriorEq a b A B → g A=g B) :
    (∫⁻ A, squareMassPower p (extractBlock A a b)*g A ∂matrixLaw W ℓ) ≤
      ENNReal.ofReal (2*(W : ℝ))*∫⁻ A, g A ∂matrixLaw W ℓ :=
  lintegral_supportedBoxBond_weighted_le (fun v ↦ Adjacent v.1.1 v.2.1)
    hW a b (fun _ _ ↦ h) hp hp' g hg hgExt

end NHBandPoisson
