module

public import NHBandPoisson.BandPairSupport
public import NHBandPoisson.IndexedPinnedPairCoordinates
public import NHBandPoisson.GaussianRowMark
public import NHBandPoisson.OpenBoxCoprime

/-! The marked ordered-pair gap measure for a Gaussian band support. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def bandRowPairGapWeight (B : BandPairSupport ℓ) (i : Site W ℓ) (j : PairEigenLabel W ℓ)
    (A : BandMatrix W ℓ) : ℝ≥0∞ :=
  gaussianRowSpectralMark W A (orderedEigenvalues A j) i (Function.Embedding.subtype
    (fun c : Site W ℓ ↦ B.adjacent i.1 c.1))

theorem measurable_bandRowPairGapWeight (B : BandPairSupport ℓ) (i : Site W ℓ) (j : PairEigenLabel W ℓ) :
    Measurable (bandRowPairGapWeight B i j) := by
  let e : BandPairActive B i ↪ Site W ℓ := Function.Embedding.subtype _
  let T (A : BandMatrix W ℓ) : BandMatrix W ℓ × ℂ := (A,orderedEigenvalues A j)
  have hT : Measurable T := measurable_id.prodMk (measurable_orderedEigenvalues.eval (a := j))
  change Measurable ((fun p : BandMatrix W ℓ × ℂ ↦ gaussianRowSpectralMark W p.1 p.2 i e) ∘ T)
  exact (measurable_gaussianRowSpectralMark i e).comp hT

noncomputable def bandRowPairGapMeasure (B : BandPairSupport ℓ) (i : Site W ℓ) : Measure (ℂ × ℂ) :=
  ∑ j : PairEigenLabel W ℓ, ∑ k : PairEigenLabel W ℓ,
    if j=k then 0 else ((bandPairMatrixLaw B W).withDensity (bandRowPairGapWeight B i j)).map
      (pairGapPoint j k)

theorem lintegral_bandRowPairGapMeasure (B : BandPairSupport ℓ) (i : Site W ℓ) {H : ℂ × ℂ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ q, H q ∂bandRowPairGapMeasure B i)=
    ∫⁻ A, ∑ j : PairEigenLabel W ℓ, ∑ k : PairEigenLabel W ℓ,
      bandRowPairGapWeight B i j A*(if j=k then 0 else H (pairGapPoint j k A))
      ∂bandPairMatrixLaw B W := by
  let F (j k : PairEigenLabel W ℓ) (A : BandMatrix W ℓ) :=
    bandRowPairGapWeight B i j A*(if j=k then 0 else H (pairGapPoint j k A))
  have hF (j k : PairEigenLabel W ℓ) : Measurable (F j k) := by
    unfold F
    split_ifs
    · exact (measurable_bandRowPairGapWeight B i j).mul measurable_const
    · exact (measurable_bandRowPairGapWeight B i j).mul (hH.comp (measurable_pairGapPoint j k))
  change (∫⁻ q, H q ∂bandRowPairGapMeasure B i)=∫⁻ A, ∑ j, ∑ k, F j k A ∂bandPairMatrixLaw B W
  unfold bandRowPairGapMeasure
  rw [lintegral_finsetSum _ (fun j _ ↦ Finset.measurable_fun_sum _ (fun k _ ↦ hF j k))]
  simp_rw [lintegral_finset_sum_measure,lintegral_finsetSum _ (fun k _ ↦ hF _ k)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : j=k
  · simp [h,F]
  · rw [if_neg h,lintegral_map hH (measurable_pairGapPoint j k)]
    let T := H ∘ pairGapPoint j k
    change (∫⁻ A, T A ∂(bandPairMatrixLaw B W).withDensity (bandRowPairGapWeight B i j))=_
    rw [lintegral_withDensity_eq_lintegral_mul (bandPairMatrixLaw B W) (measurable_bandRowPairGapWeight B i j)
      (show Measurable T from hH.comp (measurable_pairGapPoint j k))]
    simp only [F,T,Function.comp_apply,Pi.mul_apply,if_neg h]

/-- The spectral genericity needed for the finite collection of pair charts. -/
def BandPairRegularLaw (B : BandPairSupport ℓ) (W : ℕ) : Prop :=
  ∀ᵐ A ∂bandPairMatrixLaw B W, A.charpoly.Separable ∧
    ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly

theorem bandPairRegularLaw_path (hW : 0<W) : BandPairRegularLaw (.path ℓ) W := by
  unfold BandPairRegularLaw
  rw [bandPairMatrixLaw_path]
  filter_upwards [ae_openCharpoly_separable (ℓ := ℓ) hW,
    ae_openCharpoly_coprime_principalMinors (ℓ := ℓ) hW] with A hS hC using ⟨hS,hC⟩

theorem bandPairRegularLaw_ring (hW : 0<W) (hℓ : 4≤ℓ) : BandPairRegularLaw (.ring ℓ) W := by
  unfold BandPairRegularLaw
  rw [bandPairMatrixLaw_ring]
  filter_upwards [ae_charpoly_separable (ℓ := ℓ) hW,
    ae_charpoly_coprime_principalMinors hW hℓ] with A hS hC using ⟨hS,hC⟩

theorem ae_bandPairMatrixLaw_supported (B : BandPairSupport ℓ) (W : ℕ) :
    ∀ᵐ A ∂bandPairMatrixLaw B W, ∀ i j, ¬B.adjacent i.1 j.1 → A i j=0 := by
  have hS : MeasurableSet {A : BandMatrix W ℓ | ∀ i j, ¬B.adjacent i.1 j.1 → A i j=0} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases h : B.adjacent i.1 j.1
    · simp [h]
    · simpa [h] using
        (measurableSet_eq_fun (measurable_id.eval_matrix (i := i) (j := j)) (measurable_const (a := (0:ℂ))))
  unfold bandPairMatrixLaw supportedBoxLaw
  apply (ae_map_iff (continuous_assembleSupportedBox (B.entries W)).measurable.aemeasurable hS).mpr
  exact Filter.Eventually.of_forall (fun x i j h ↦ by simp [assembleSupportedBox,BandPairSupport.entries,h])

end NHBandPoisson
