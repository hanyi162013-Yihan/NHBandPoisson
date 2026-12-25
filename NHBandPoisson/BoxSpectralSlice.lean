module

public import NHBandPoisson.OpenRegularSpectralMoment
public import NHBandPoisson.BoxUnweightedMatrixMark

/-! Interpret each pinned Gaussian row average as a measure on matrices
at the prescribed eigenvalue. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev BoxRowSliceSample (P : BoxEntrySupport W ℓ) (i : Site W ℓ) :=
  (BoxRowExterior P i → ℂ) × (BoxRowColumns P i → ℂ)

noncomputable def boxRowSliceSource (P : BoxEntrySupport W ℓ) [DecidablePred P] (i : Site W ℓ) :
    Measure (BoxRowSliceSample P i) :=
  (Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
    (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))

noncomputable def boxRowSliceMatrix (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (z : ℂ) (p : BoxRowSliceSample P i) : BandMatrix W ℓ :=
  let A := assembleBoxRowExterior P i p.1
  let e := Function.Embedding.subtype (fun j ↦ P (i,j))
  addGaussianRow A i e (gaussianPinnedBoxRow P A z i p.2)

theorem measurable_boxRowSliceMatrix (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (z : ℂ) : Measurable (boxRowSliceMatrix P i z) := by
  let J := BoxRowColumns P i
  let A (p : BoxRowSliceSample P i) := assembleBoxRowExterior P i p.1
  let e := Function.Embedding.subtype (fun j ↦ P (i,j))
  let c (p : BoxRowSliceSample P i) (j : J) := pinnedRowCandidate (A p) z i (e j)
  let R (p : BoxRowSliceSample P i) := gaussianRowAtAction (c p) z p.2
  have hA : Measurable A := (continuous_assembleBoxRowExterior P i).measurable.comp measurable_fst
  have hC : Measurable c := measurable_pi_iff.mpr fun j ↦
    (measurable_pinnedRowCandidate_value z i (e j)).comp hA
  have hR : Measurable R := measurable_gaussianRowAtAction_joint.comp
    (hC.prodMk (measurable_const.prodMk measurable_snd))
  exact (continuous_addGaussianRow_joint i e).measurable.comp (hA.prodMk hR)

noncomputable def boxRowSliceWeight (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (z : ℂ) (x : BoxRowExterior P i → ℂ) : ℝ≥0∞ :=
  let A := assembleBoxRowExterior P i x
  let e := Function.Embedding.subtype (fun j ↦ P (i,j))
  let v := gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z i e
  ENNReal.ofReal (Real.exp (-‖z‖^2/v)/Real.pi)

theorem measurable_boxRowSliceWeight (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (z : ℂ) : Measurable (boxRowSliceWeight P i z) := by
  let e := Function.Embedding.subtype (fun j ↦ P (i,j))
  let A := assembleBoxRowExterior P i
  have hA : Measurable A := (continuous_assembleBoxRowExterior P i).measurable
  let k (x : BoxRowExterior P i → ℂ) : BandMatrix W ℓ × ℂ := (A x,z)
  let V (p : BandMatrix W ℓ × ℂ) := gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) p.1 p.2 i e
  have hk : Measurable k := hA.prodMk measurable_const
  have hV : Measurable V := measurable_gaussianRowSpectralVariance _ i e
  have hR : Measurable (fun x ↦ Real.exp (-‖z‖^2/V (k x))/Real.pi) :=
    (Real.measurable_exp.comp (measurable_const.div (hV.comp hk))).div_const _
  change Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-‖z‖^2/V (k x))/Real.pi))
  exact ENNReal.measurable_ofReal.comp hR

noncomputable def boxRowSpectralSlice (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (z : ℂ) : Measure (BandMatrix W ℓ) :=
  ((boxRowSliceSource P i).withDensity (fun p ↦ boxRowSliceWeight P i z p.1)).map
    (boxRowSliceMatrix P i z)

theorem lintegral_boxRowSpectralSlice (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (z : ℂ) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A,H (z,A) ∂boxRowSpectralSlice P i z)=boxRowMarkedDensity P i H z := by
  let T := boxRowSliceMatrix P i z
  let G (p : BoxRowSliceSample P i) := boxRowSliceWeight P i z p.1
  have hT : Measurable T := measurable_boxRowSliceMatrix P i z
  have hG : Measurable G := (measurable_boxRowSliceWeight P i z).comp measurable_fst
  have hHz : Measurable (fun A : BandMatrix W ℓ ↦ H (z,A)) := hH.comp
    (measurable_const.prodMk measurable_id)
  have hHT : Measurable (fun p ↦ H (z,T p)) := hHz.comp hT
  unfold boxRowSpectralSlice
  rw [lintegral_map hHz hT,lintegral_withDensity_eq_lintegral_mul _ hG hHT]
  change (∫⁻ p,G p*H (z,T p) ∂boxRowSliceSource P i)=_
  have hGT : Measurable (fun p ↦ G p*H (z,T p)) := hG.mul hHT
  unfold boxRowSliceSource boxRowMarkedDensity gaussianRowMarkedIntensity
  rw [lintegral_prod _ hGT.aemeasurable]
  apply lintegral_congr
  intro x
  have hK : Measurable (fun ξ ↦ H (z,T (x,ξ))) :=
    hHT.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ ξ,boxRowSliceWeight P i z x*H (z,T (x,ξ))
      ∂Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))=
    boxRowSliceWeight P i z x*(∫⁻ ξ,H (z,T (x,ξ)) ∂Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))
  exact lintegral_const_mul _ hK

/-- The per-site spectral slice with the spectral projector mark `Γ`. -/
noncomputable def boxSigma (P : BoxEntrySupport W ℓ) [DecidablePred P] (z : ℂ) :
    Measure (BandMatrix W ℓ) :=
  (((W*ℓ:ℕ):ℝ≥0∞)⁻¹) • ∑ i : Site W ℓ,boxRowSpectralSlice P i z

theorem lintegral_boxSigma (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (z : ℂ) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A,H (z,A) ∂boxSigma P z)=boxMarkedDensity P H z := by
  unfold boxSigma boxMarkedDensity
  rw [lintegral_smul_measure,lintegral_finsetSum_measure,smul_eq_mul]
  simp_rw [lintegral_boxRowSpectralSlice P _ z hH]

theorem boxSigma_univ_eq_markedDensity (P : BoxEntrySupport W ℓ) [DecidablePred P] (z : ℂ) :
    boxSigma P z Set.univ=boxMarkedDensity P (fun _ ↦ 1) z := by
  simpa only [lintegral_const,one_mul] using lintegral_boxSigma P z (measurable_const (a:=(1:ℝ≥0∞)))

theorem isFiniteMeasure_boxSigma (P : BoxEntrySupport W ℓ) [DecidablePred P] (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) :
    IsFiniteMeasure (boxSigma P z) := by
  constructor
  rw [boxSigma_univ_eq_markedDensity]
  exact (boxMarkedDensity_one_le P hW hℓ z).trans_lt ENNReal.ofReal_lt_top

theorem measurable_boxSigma_withDensity (P : BoxEntrySupport W ℓ) [DecidablePred P]
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun z ↦ (boxSigma P z).withDensity (fun A ↦ H (z,A))) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  let F : BandMatrix W ℓ → ℝ≥0∞ := S.indicator 1
  let G (p : ℂ × BandMatrix W ℓ) := H p*F p.2
  have hF : Measurable F := measurable_const.indicator hS
  have hG : Measurable G := hH.mul (hF.comp measurable_snd)
  have hD : Measurable (boxMarkedDensity P G) :=
    measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ ↦ measurable_boxRowMarkedDensity P i hG))
  have he (z : ℂ) : ((boxSigma P z).withDensity (fun A ↦ H (z,A))) S=boxMarkedDensity P G z := by
    rw [← lintegral_indicator_one hS]
    have hHz : Measurable (fun A : BandMatrix W ℓ ↦ H (z,A)) :=
      hH.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ hHz hF]
    exact lintegral_boxSigma P z hG
  simp_rw [he]
  exact hD

theorem ringSigma_univ_eq_spectralTail (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) :
    boxSigma (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) z Set.univ=
      ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*
        ENNReal.ofReal ((expectedSpectrum (matrixLaw W ℓ)).real {w : ℂ | ‖z‖<‖w‖}/Real.pi) := by
  rw [boxSigma_univ_eq_markedDensity,ringMarkedDensity_one_eq_spectralTail hW hℓ]

theorem openSigma_univ_eq_spectralTail (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) :
    boxSigma (fun p : Site W ℓ × Site W ℓ ↦ OpenAdjacent p.1.1 p.2.1) z Set.univ=
      ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*
        ENNReal.ofReal ((expectedSpectrum (openMatrixLaw W ℓ)).real {w : ℂ | ‖z‖<‖w‖}/Real.pi) := by
  rw [boxSigma_univ_eq_markedDensity,openMarkedDensity_one_eq_spectralTail hW hℓ]

end NHBandPoisson
