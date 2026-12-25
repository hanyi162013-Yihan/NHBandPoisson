module

public import NHBandPoisson.GaussianPinnedBoxMeasure
public import NHBandPoisson.OpenBoxCoprime

/-! Marked averaging transfers almost sure spectral regularity to the
Gaussian row samples conditioned on an eigenvalue. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

def boxSpectralRegularSet (W ℓ : ℕ) : Set (ℂ × BandMatrix W ℓ) :=
  {p | p.2.charpoly.Separable ∧ p.2.charpoly.IsRoot p.1 ∧
    ∀ i, (principalMinor p.2 i).charpoly.eval p.1≠0}

theorem measurableSet_boxSpectralRegularSet (W ℓ : ℕ) :
    MeasurableSet (boxSpectralRegularSet W ℓ) := by
  let X := ℂ × BandMatrix W ℓ
  have hSep : MeasurableSet {p : X | p.2.charpoly.Separable} :=
    measurableSet_charpoly_separable.preimage measurable_snd
  have hRoot : MeasurableSet {p : X | p.2.charpoly.IsRoot p.1} := by
    simp only [Polynomial.IsRoot.def]
    exact measurableSet_eq_fun (continuous_eval_charpoly_joint.measurable.comp measurable_swap) measurable_const
  have hM (i : Site W ℓ) : MeasurableSet {p : X | (principalMinor p.2 i).charpoly.eval p.1≠0} :=
    (measurableSet_eq_fun ((continuous_principalMinor_spectral_joint i).measurable.comp measurable_swap)
      measurable_const).compl
  have hEq : {p : X | ∀ i, (principalMinor p.2 i).charpoly.eval p.1≠0} =
      ⋂ i : Site W ℓ, {p : X | (principalMinor p.2 i).charpoly.eval p.1≠0} := by
    ext p
    simp
  have hAll : MeasurableSet {p : X | ∀ i, (principalMinor p.2 i).charpoly.eval p.1≠0} := by
    rw [hEq]
    exact MeasurableSet.iInter hM
  exact hSep.inter (hRoot.inter hAll)

theorem mem_boxSpectralRegularSet_orderedEigenvalues (A : BandMatrix W ℓ)
    (hS : A.charpoly.Separable) (hC : ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly)
    (j : Fin (Fintype.card (Site W ℓ))) :
    (orderedEigenvalues A j,A)∈boxSpectralRegularSet W ℓ := by
  refine ⟨hS,orderedEigenvalues_isRoot A j,fun i ↦ ?_⟩
  have h := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mp (hC i)
    (orderedEigenvalues A j)
  simp only [Polynomial.coe_aeval_eq_eval] at h
  exact h.resolve_left (fun hne ↦ hne (Polynomial.IsRoot.def.mp (orderedEigenvalues_isRoot A j)))

private noncomputable def badBoxSpectrumMark (p : ℂ × BandMatrix W ℓ) : ℝ≥0∞ :=
  (boxSpectralRegularSet W ℓ)ᶜ.indicator 1 p

private theorem measurable_badBoxSpectrumMark (W ℓ : ℕ) :
    Measurable (badBoxSpectrumMark (W := W) (ℓ := ℓ)) :=
  measurable_const.indicator (measurableSet_boxSpectralRegularSet W ℓ).compl

theorem ae_ae_gaussianPinnedBox_spectralRegular (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (μ : Measure (BandMatrix W ℓ)) (hW : 0<W) (a : Site W ℓ) (ha : P (a,a))
    (hμ : μ = ((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
      (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a))
    (hS : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ, ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly) :
    ∀ᵐ z : ℂ ∂volume, ∀ᵐ p ∂μ.prod (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W)),
      (z,gaussianPinnedBoxMatrix P p.1 z a p.2)∈boxSpectralRegularSet W ℓ := by
  let H := badBoxSpectrumMark (W := W) (ℓ := ℓ)
  have hH : Measurable H := measurable_badBoxSpectrumMark W ℓ
  have hZero : (∫⁻ A, boxRowMarkedSpectralSum P a H A ∂μ)=0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [hS,hC] with A hA hM
    unfold boxRowMarkedSpectralSum
    apply Finset.sum_eq_zero
    intro j _
    have hGood := mem_boxSpectralRegularSet_orderedEigenvalues A hA hM j
    simp [H,badBoxSpectrumMark,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hGood)]
  rw [lintegral_boxRowMarkedSpectralSum P hW a ha μ hμ hS hH] at hZero
  have hz := (lintegral_eq_zero_iff (measurable_boxRowMarkedDensity P a hH)).mp hZero
  filter_upwards [hz] with z hz
  rw [boxRowMarkedDensity_eq_lintegral_pinnedBox P a z μ hμ hH] at hz
  have hsample := (lintegral_eq_zero_iff (measurable_boxPinnedMarkedIntegrand P a z hH)).mp hz
  filter_upwards [hsample] with p hp
  by_contra hn
  have hB : (z,gaussianPinnedBoxMatrix P p.1 z a p.2)∈(boxSpectralRegularSet W ℓ)ᶜ := hn
  unfold boxPinnedMarkedIntegrand H badBoxSpectrumMark at hp
  simp only [Set.indicator_of_mem hB,Pi.one_apply,mul_one] at hp
  exact (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) Real.pi_pos)).ne' hp

theorem ae_ae_openGaussianPinnedBox_spectralRegular (hW : 0<W) (a : Site W ℓ) :
    let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
    ∀ᵐ z : ℂ ∂volume, ∀ᵐ p ∂(openMatrixLaw W ℓ).prod (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W)),
      (z,gaussianPinnedBoxMatrix P p.1 z a p.2)∈boxSpectralRegularSet W ℓ :=
  ae_ae_gaussianPinnedBox_spectralRegular _ (openMatrixLaw W ℓ) hW a (Or.inl rfl)
    (openMatrixLaw_eq_map_splitBoxRow W ℓ a) (ae_openCharpoly_separable hW)
    (ae_openCharpoly_coprime_principalMinors hW)

theorem ae_ae_ringGaussianPinnedBox_spectralRegular (hW : 0<W) (hℓ : 4≤ℓ) (a : Site W ℓ) :
    let P : BoxEntrySupport W ℓ := fun p ↦ Adjacent p.1.1 p.2.1
    ∀ᵐ z : ℂ ∂volume, ∀ᵐ p ∂(matrixLaw W ℓ).prod (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W)),
      (z,gaussianPinnedBoxMatrix P p.1 z a p.2)∈boxSpectralRegularSet W ℓ :=
  ae_ae_gaussianPinnedBox_spectralRegular _ (matrixLaw W ℓ) hW a (Or.inl rfl)
    (matrixLaw_eq_map_splitBoxRow W ℓ a) (ae_charpoly_separable hW)
    (ae_charpoly_coprime_principalMinors hW hℓ)

end NHBandPoisson
