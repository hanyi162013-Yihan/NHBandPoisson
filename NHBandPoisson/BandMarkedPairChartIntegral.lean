module

public import NHBandPoisson.BandMarkedPairChartWeight
public import NHBandPoisson.BandMarkedPairGapMeasure

/-! Exact integration of the marked pair point process over the chosen
spectral branches. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

abbrev BandAdmissiblePairPivots (Spt : BandPairSupport ℓ) (W : ℕ) :=
  {q : BandPairPivots Spt W // ∀ r, q r≠bandPairDiagonalLabel Spt r}

set_option maxHeartbeats 2300000 in
theorem lintegral_bandRowPairGapMeasure_eq_markedCharts (Spt : BandPairSupport ℓ) (hW : 0<W) (hReg : BandPairRegularLaw Spt W)
    (i a : Site W ℓ) {H : ℂ × ℂ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ y, H y ∂bandRowPairGapMeasure Spt a)=
      ∑ j : PairEigenLabel W ℓ, ∑ k : PairEigenLabel W ℓ, if j=k then 0 else
        ∑ q : BandAdmissiblePairPivots Spt W,
          (∫⁻ x in bandPairSpectralBranch q.val i j k,
            bandMarkedPairChartWeight q.val i a x*H (x.1.1 i,x.1.2 i-x.1.1 i)) := by
  classical
  let Q := BandAdmissiblePairPivots Spt W
  let μ := bandPairMatrixLaw Spt W
  let e : BandPairActive Spt a ↪ Site W ℓ := Function.Embedding.subtype _
  let G (q : BandMatrix W ℓ × (BandVector W ℓ × BandVector W ℓ)) :=
    gaussianRowSpectralMark W q.1 (q.2.1 i) a e * H (q.2.1 i,q.2.2 i-q.2.1 i)
  have hZ : Measurable (fun q : BandMatrix W ℓ × (BandVector W ℓ × BandVector W ℓ) ↦ q.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hT : Measurable (fun q : BandMatrix W ℓ × (BandVector W ℓ × BandVector W ℓ) ↦ q.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  have hG : Measurable G :=
    ((measurable_gaussianRowSpectralMark a e).comp (measurable_fst.prodMk hZ)).mul
      (hH.comp (hZ.prodMk (hT.sub hZ)))
  let F (j k : PairEigenLabel W ℓ) (A : BandMatrix W ℓ) :=
    bandRowPairGapWeight Spt a j A * (if j=k then 0 else H (pairGapPoint j k A))
  have hF (j k : PairEigenLabel W ℓ) : Measurable (F j k) := by
    unfold F
    split_ifs
    · exact (measurable_bandRowPairGapWeight Spt a j).mul measurable_const
    · exact (measurable_bandRowPairGapWeight Spt a j).mul (hH.comp (measurable_pairGapPoint j k))
  rw [lintegral_bandRowPairGapMeasure Spt a hH]
  change (∫⁻ A, ∑ j, ∑ k, F j k A ∂μ)=_
  rw [lintegral_finsetSum _ (fun j _ ↦ Finset.measurable_fun_sum _ (fun k _ ↦ hF j k))]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_finsetSum _ (fun k _ ↦ hF j k)]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hjk : j=k
  · simp [F,hjk]
  rw [if_neg hjk]
  let L (A : BandMatrix W ℓ) := G (A,pinnedIndexedPair i j k A)
  let S (q : Q) := bandPairMatrixGoodSet q.val i j k
  have hL : Measurable L := hG.comp (measurable_id.prodMk (measurable_pinnedIndexedPair i j k))
  have hS (q : Q) : MeasurableSet (S q) := measurableSet_bandPairMatrixGoodSet q.val i j k
  have hI : ∀ᵐ A ∂μ, F j k A=∑ q : Q, (S q).indicator L A := by
    filter_upwards [hReg,ae_bandPairMatrixLaw_supported Spt W] with A hC hSupp
    have hJ := mem_boxSpectralRegularSet_orderedEigenvalues A hC.1 hC.2 j
    have hK := mem_boxSpectralRegularSet_orderedEigenvalues A hC.1 hC.2 k
    obtain ⟨q,hQ⟩ := exists_bandPairChosenChart_of_indexedRegular Spt A hSupp i hjk hJ hK
    let q₀ : Q := ⟨q,fun r ↦ (twoRowPivotDet_ne_zero_imp_ne (hQ.1 r)).symm⟩
    have hMem : A∈S q₀ := ⟨hQ,hJ,hK⟩
    have hUniq (q' : Q) (h : q'≠q₀) : A∉S q' := by
      intro hA
      exact h (Subtype.ext (eq_of_mem_bandPairChosenChart hA.1 hQ))
    rw [Finset.sum_eq_single_of_mem q₀ (Finset.mem_univ _),indicator_of_mem hMem]
    · simp only [L,G,pinnedIndexedPair,pinnedCoordinates_at_pin,indexedRightEigenpair,
        F,if_neg hjk,bandRowPairGapWeight,pairGapPoint,e]
    · intro q' _ h
      exact indicator_of_notMem (hUniq q' h) _
  rw [lintegral_congr_ae hI,lintegral_finsetSum _ (fun q _ ↦ hL.indicator (hS q))]
  apply Finset.sum_congr rfl
  intro q _
  rw [lintegral_indicator (hS q),setLIntegral_bandPairLabeledGaussianChart hW q.val q.property i j k hG]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_bandPairSpectralBranch q.val i j k)]
    with x hx
  rw [bandMarkedPairChartWeight_eq_jacobian hW q.val i a x hx]
  unfold G
  ac_rfl

end NHBandPoisson
