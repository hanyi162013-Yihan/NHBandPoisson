module

public import NHBandPoisson.GaussianRowAveraging
public import NHBandPoisson.SimpleSpectrum

/-! The marked Gaussian row identity for periodic and ordinary open boxes. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The marked eigenvalue count weighted by a single row's cofactor mark. -/
noncomputable def boxRowMarkedSpectralSum (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (H : ℂ × BandMatrix W ℓ → ℝ≥0∞) (A : BandMatrix W ℓ) : ℝ≥0∞ :=
  ∑ j, (let z := orderedEigenvalues A j
    gaussianRowSpectralMark W A z i (Function.Embedding.subtype (fun k ↦ P (i,k))) * H (z,A))

theorem measurable_boxRowMarkedSpectralSum (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    Measurable (boxRowMarkedSpectralSum P i H) := by
  apply Finset.measurable_fun_sum
  intro j _
  have hE : Measurable (fun A : BandMatrix W ℓ ↦ orderedEigenvalues A j) :=
    measurable_orderedEigenvalues.eval (a := j)
  exact ((measurable_gaussianRowSpectralMark i (Function.Embedding.subtype (fun k ↦ P (i,k)))).comp
    (measurable_id.prodMk hE)).mul (hH.comp (hE.prodMk measurable_id))

/-- The density of the single-row marked intensity, before division by
the number of sites. -/
noncomputable def boxRowMarkedDensity (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (H : ℂ × BandMatrix W ℓ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, gaussianRowMarkedIntensity W (assembleBoxRowExterior P i x) z
    i (Function.Embedding.subtype (fun k ↦ P (i,k))) H
      ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)

theorem measurable_boxRowMarkedDensity (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    Measurable (boxRowMarkedDensity P i H) :=
  ((measurable_gaussianRowMarkedIntensity i (Function.Embedding.subtype (fun k ↦ P (i,k))) hH).comp
    (((continuous_assembleBoxRowExterior P i).measurable.comp measurable_snd).prodMk measurable_fst)).lintegral_prod_right'

/-- Almost every exterior and set of off-pin entries admits a diagonal
at which the assembled matrix has simple spectrum. -/
private theorem ae_boxRowOffPin_exists_simple (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (hi : P (i,i)) (μ : Measure (BandMatrix W ℓ))
    (hμ : μ = ((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
      (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i))
    (hs : ∀ᵐ A ∂μ, A.charpoly.Separable) :
    ∀ᵐ x ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W),
      ∀ᵐ y ∂Measure.pi (fun _ : RowOffPin (⟨i,hi⟩ : BoxRowColumns P i) ↦ entryLaw W),
        ∃ d, (addPinDiagonal (assembleSplitBoxRow P i (x,insertPinnedRow ⟨i,hi⟩ (y,0))) i d).charpoly.Separable := by
  let p : BoxRowColumns P i := ⟨i,hi⟩
  let ν := Measure.pi (fun _ : RowOffPin p ↦ entryLaw W)
  let ρ := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  have hm := (continuous_assembleSplitBoxRow P i).measurable
  have hprod := (ae_map_iff hm.aemeasurable measurableSet_charpoly_separable).mp (hμ ▸ hs)
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
  let M (r : BoxRowColumns P i → ℂ) := assembleSplitBoxRow P i (x,r)
  have hM : Measurable M := hm.comp (measurable_const.prodMk measurable_id)
  have hspl : (ν.prod (entryLaw W)).map (insertPinnedRow p) = ρ := by
    simp only [ν, ρ, entryLaw_eq_circularGaussian]
    exact map_prod_insertPinnedRow _ p
  have hx' : ∀ᵐ r ∂(ν.prod (entryLaw W)).map (insertPinnedRow p), (M r).charpoly.Separable :=
    hspl.symm ▸ hx
  have hsplit := (ae_map_iff (continuous_insertPinnedRow p).measurable.aemeasurable
    (measurableSet_charpoly_separable.preimage hM)).mp hx'
  filter_upwards [Measure.ae_ae_of_ae_prod hsplit] with y hy
  obtain ⟨d, hd⟩ := hy.exists
  refine ⟨d, ?_⟩
  let e := Function.Embedding.subtype (fun k ↦ P (i,k))
  exact (addGaussianRow_insertPinnedRow (assembleBoxRowExterior P i x) i e p rfl y d) ▸ hd

set_option maxHeartbeats 650000 in
/-- Single-row marked averaging after integrating the Gaussian exterior. -/
theorem lintegral_boxRowMarkedSpectralSum (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0 < W) (i : Site W ℓ) (hi : P (i,i)) (μ : Measure (BandMatrix W ℓ))
    (hμ : μ = ((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
      (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i))
    (hs : ∀ᵐ A ∂μ, A.charpoly.Separable)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A, boxRowMarkedSpectralSum P i H A ∂μ) = ∫⁻ z, boxRowMarkedDensity P i H z := by
  let ν := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let ρ := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  let F := boxRowMarkedSpectralSum P i H
  let e := Function.Embedding.subtype (fun k ↦ P (i,k))
  let G (x : BoxRowExterior P i → ℂ) (z : ℂ) :=
    gaussianRowMarkedIntensity W (assembleBoxRowExterior P i x) z i e H
  have hF : Measurable F := measurable_boxRowMarkedSpectralSum P i hH
  have hm := (continuous_assembleSplitBoxRow P i).measurable
  have hEZ : Measurable (fun p : (BoxRowExterior P i → ℂ) × ℂ ↦
      (assembleBoxRowExterior P i p.1,p.2)) :=
    (((continuous_assembleBoxRowExterior P i).measurable.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable (fun p : (BoxRowExterior P i → ℂ) × ℂ ↦ G p.1 p.2) := by
    change Measurable ((fun p : BandMatrix W ℓ × ℂ ↦ gaussianRowMarkedIntensity W p.1 p.2 i e H) ∘
      fun p : (BoxRowExterior P i → ℂ) × ℂ ↦ (assembleBoxRowExterior P i p.1,p.2))
    exact (measurable_gaussianRowMarkedIntensity i e hH).comp hEZ
  have hFM : Measurable (fun p : (BoxRowExterior P i → ℂ) × (BoxRowColumns P i → ℂ) ↦
      F (assembleSplitBoxRow P i p)) := hF.comp hm
  change (∫⁻ A, F A ∂μ) = _
  rw [hμ, lintegral_map hF hm, lintegral_prod _ hFM.aemeasurable]
  have hOne : ∀ᵐ x ∂ν, (∫⁻ y, F (assembleSplitBoxRow P i (x,y)) ∂ρ) = ∫⁻ z, G x z := by
    filter_upwards [ae_boxRowOffPin_exists_simple P i hi μ hμ hs] with x hx
    have hzero (j : Site W ℓ) : assembleBoxRowExterior P i x i j = 0 := by
      by_cases h : P (i,j) <;> simp [assembleBoxRowExterior, h]
    exact lintegral_gaussian_row_spectralAveraging hW (assembleBoxRowExterior P i x) i e
      ⟨i,hi⟩ rfl hzero hx hH
  exact (lintegral_congr_ae hOne).trans (lintegral_lintegral_swap (f := G) hG.aemeasurable)

theorem lintegral_ringRowMarkedSpectralSum (hW : 0 < W) (i : Site W ℓ)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A, boxRowMarkedSpectralSum (fun p ↦ Adjacent p.1.1 p.2.1) i H A ∂matrixLaw W ℓ) =
      ∫⁻ z, boxRowMarkedDensity (fun p ↦ Adjacent p.1.1 p.2.1) i H z :=
  lintegral_boxRowMarkedSpectralSum _ hW i (Or.inl rfl) (matrixLaw W ℓ)
    (matrixLaw_eq_map_splitBoxRow W ℓ i) (ae_charpoly_separable hW) hH

theorem lintegral_openRowMarkedSpectralSum (hW : 0 < W) (i : Site W ℓ)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A, boxRowMarkedSpectralSum (fun p ↦ OpenAdjacent p.1.1 p.2.1) i H A ∂openMatrixLaw W ℓ) =
      ∫⁻ z, boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i H z :=
  lintegral_boxRowMarkedSpectralSum _ hW i (Or.inl rfl) (openMatrixLaw W ℓ)
    (openMatrixLaw_eq_map_splitBoxRow W ℓ i) (ae_openCharpoly_separable hW) hH

end NHBandPoisson
