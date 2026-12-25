module

public import NHBandPoisson.FiniteDensitySmoothness

/-! Smooth mean density for bounded marks that are unchanged by scalar
shifts, including marks of the left and right eigenlines. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Expected spectral counting measure with a nonnegative eigenvalue mark. -/
noncomputable def markedExpectedSpectrum (μ : Measure (BandMatrix W ℓ))
    (H : ℂ × BandMatrix W ℓ → ℝ≥0∞) : Measure ℂ :=
  ∑ j : Fin (Fintype.card (Site W ℓ)),
    (μ.withDensity (fun A ↦ H (orderedEigenvalues A j,A))).map (fun A ↦ orderedEigenvalues A j)

theorem lintegral_markedExpectedSpectrum (μ : Measure (BandMatrix W ℓ))
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z,F z ∂markedExpectedSpectrum μ H)=
      ∫⁻ A,∑ j,H (orderedEigenvalues A j,A)*F (orderedEigenvalues A j) ∂μ := by
  let Z (j : Fin (Fintype.card (Site W ℓ))) (A : BandMatrix W ℓ) := orderedEigenvalues A j
  have hZ (j : Fin (Fintype.card (Site W ℓ))) : Measurable (Z j) :=
    measurable_orderedEigenvalues.eval
  have hJ (j : Fin (Fintype.card (Site W ℓ))) : Measurable (fun A ↦ H (Z j A,A)) :=
    hH.comp ((hZ j).prodMk measurable_id)
  have hFJ (j : Fin (Fintype.card (Site W ℓ))) : Measurable (fun A ↦ F (Z j A)) :=
    hF.comp (hZ j)
  have hHF (j : Fin (Fintype.card (Site W ℓ))) :
      Measurable (fun A ↦ H (Z j A,A)*F (Z j A)) := (hJ j).mul (hFJ j)
  unfold markedExpectedSpectrum
  rw [lintegral_finsetSum_measure,lintegral_finsetSum _ (fun j _ ↦ hHF j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_map hF (hZ j),lintegral_withDensity_eq_lintegral_mul _ (hJ j) (hFJ j)]
  rfl

theorem isFiniteMeasure_markedExpectedSpectrum (μ : Measure (BandMatrix W ℓ)) [IsFiniteMeasure μ]
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) {M : ℝ≥0∞} (hM : M≠⊤)
    (hBound : ∀ p,H p≤M) : IsFiniteMeasure (markedExpectedSpectrum μ H) := by
  constructor
  have h := lintegral_markedExpectedSpectrum μ hH (measurable_const (a:=(1:ℝ≥0∞)))
  simp only [mul_one,lintegral_const,one_mul] at h
  rw [h]
  refine (lintegral_mono (g:=fun _ ↦ (Fintype.card (Site W ℓ):ℝ≥0∞)*M) fun A ↦ ?_).trans_lt ?_
  · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (Fintype.card (Site W ℓ)))))
        (fun j _ ↦ hBound (orderedEigenvalues A j,A))
  · rw [lintegral_const]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hM) (measure_ne_top μ Set.univ))

set_option maxHeartbeats 1000000 in
theorem markedExpectedSpectrum_scalarShift_eq_map (ν : Measure (BandMatrix W ℓ)) [SFinite ν]
    (σ : ℝ≥0) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H)
    (hShift : ∀ (A : BandMatrix W ℓ) z t,H (z+t,addScalarMatrix (t,A))=H (z,A))
    [SFinite (markedExpectedSpectrum ν H)] :
    markedExpectedSpectrum (((circularGaussian σ).prod ν).map addScalarMatrix) H=
      ((circularGaussian σ).prod (markedExpectedSpectrum ν H)).map (fun p : ℂ × ℂ ↦ p.2+p.1) := by
  ext S hS
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one hS]
  let F : ℂ → ℝ≥0∞ := S.indicator 1
  let G (A : BandMatrix W ℓ) := ∑ j,H (orderedEigenvalues A j,A)*F (orderedEigenvalues A j)
  let B (p : ℂ × ℂ) := F (p.2+p.1)
  have hF : Measurable F := measurable_const.indicator hS
  have hG : Measurable G := by
    apply Finset.measurable_fun_sum
    intro j _
    have hZ : Measurable (fun A : BandMatrix W ℓ ↦ orderedEigenvalues A j) := measurable_orderedEigenvalues.eval
    exact (hH.comp (hZ.prodMk measurable_id)).mul (hF.comp hZ)
  have hAdd : Measurable (fun p : ℂ × ℂ ↦ p.2+p.1) := measurable_snd.add measurable_fst
  have hB : Measurable B := hF.comp hAdd
  rw [lintegral_markedExpectedSpectrum _ hH hF,lintegral_map hG (continuous_addScalarMatrix W ℓ).measurable,
    lintegral_map hF hAdd]
  have hGA : Measurable (fun p : ℂ × BandMatrix W ℓ ↦ G (addScalarMatrix p)) :=
    hG.comp (continuous_addScalarMatrix W ℓ).measurable
  change (∫⁻ p,G (addScalarMatrix p) ∂(circularGaussian σ).prod ν)=
    ∫⁻ p,B p ∂(circularGaussian σ).prod (markedExpectedSpectrum ν H)
  rw [lintegral_prod _ hGA.aemeasurable,lintegral_prod _ hB.aemeasurable]
  apply lintegral_congr
  intro t
  have hFₜ : Measurable (fun w : ℂ ↦ F (w+t)) := hF.comp (measurable_id.add measurable_const)
  change (∫⁻ A,G (addScalarMatrix (t,A)) ∂ν)=
    ∫⁻ w,F (w+t) ∂markedExpectedSpectrum ν H
  rw [lintegral_markedExpectedSpectrum ν hH hFₜ]
  apply lintegral_congr
  intro A
  change (∑ j,H (orderedEigenvalues (A+t • 1) j,A+t • 1)*F (orderedEigenvalues (A+t • 1) j))=
    ∑ j,H (orderedEigenvalues A j,A)*F (orderedEigenvalues A j+t)
  have h := sum_orderedEigenvalues_add_scalar A t (fun z ↦ H (z,addScalarMatrix (t,A))*F z)
  change _=∑ j,H (orderedEigenvalues A j+t,addScalarMatrix (t,A))*F (orderedEigenvalues A j+t) at h
  simp_rw [hShift A] at h
  exact h

set_option maxHeartbeats 1100000 in
theorem gaussianTranslation_eq_withDensity (μ : Measure ℂ) [SFinite μ]
    {σ : ℝ≥0} (hσ : 0<σ) :
    ((circularGaussian σ).prod μ).map (fun p : ℂ × ℂ ↦ p.2+p.1)=
      volume.withDensity (gaussianTranslatedDensity μ σ) := by
  ext S hS
  rw [← lintegral_indicator_one hS,withDensity_apply _ hS,← lintegral_indicator hS]
  let F : ℂ → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_const.indicator hS
  have hSum : Measurable (fun p : ℂ × ℂ ↦ p.2+p.1) := measurable_snd.add measurable_fst
  have hG : Measurable (fun p : ℂ × ℂ ↦ F (p.2+p.1)) := hF.comp hSum
  change (∫⁻ z,F z ∂((circularGaussian σ).prod μ).map (fun p : ℂ × ℂ ↦ p.2+p.1))=
    ∫⁻ z,S.indicator (gaussianTranslatedDensity μ σ) z
  rw [lintegral_map hF hSum,lintegral_prod_symm' _ hG]
  have hInner (w : ℂ) :
      (∫⁻ t,F (w+t) ∂circularGaussian σ)=∫⁻ z,circularGaussianDensity σ (z-w)*F z := by
    have hT : Measurable (fun t : ℂ ↦ F (w+t)) := hF.comp (measurable_const.add measurable_id)
    rw [circularGaussian_eq_withDensity hσ.ne',
      lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity σ) hT]
    let J (z : ℂ) := circularGaussianDensity σ (z-w)*F z
    have hJ : Measurable J := ((measurable_circularGaussianDensity σ).comp
      (measurable_id.sub measurable_const)).mul hF
    refine (lintegral_congr (fun t : ℂ ↦ ?_)).trans
      ((measurePreserving_add_right (volume : Measure ℂ) w).lintegral_comp hJ)
    change circularGaussianDensity σ t*F (w+t)=circularGaussianDensity σ (t+w-w)*F (t+w)
    rw [add_sub_cancel_right,add_comm w t]
  simp_rw [hInner]
  let G (p : ℂ × ℂ) := circularGaussianDensity σ (p.2-p.1)*F p.2
  have hG' : Measurable G := ((measurable_circularGaussianDensity σ).comp
    (measurable_snd.sub measurable_fst)).mul (hF.comp measurable_snd)
  change (∫⁻ w,∫⁻ z,G (w,z) ∂volume ∂μ)=_
  rw [lintegral_lintegral_swap hG'.aemeasurable]
  apply lintegral_congr
  intro z
  have hK : Measurable (fun w : ℂ ↦ circularGaussianDensity σ (z-w)) :=
    (measurable_circularGaussianDensity σ).comp (measurable_const.sub measurable_id)
  change (∫⁻ w,circularGaussianDensity σ (z-w)*F z ∂μ)=_
  rw [lintegral_mul_const _ hK]
  by_cases hz : z∈S <;> simp [F,gaussianTranslatedDensity,hz]

theorem exists_smooth_markedDensity_scalarShift (ν : Measure (BandMatrix W ℓ)) [IsFiniteMeasure ν]
    {σ : ℝ≥0} (hσ : 0<σ) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H)
    {M : ℝ≥0∞} (hM : M≠⊤) (hBound : ∀ p,H p≤M)
    (hShift : ∀ (A : BandMatrix W ℓ) z t,H (z+t,addScalarMatrix (t,A))=H (z,A)) :
    ∃ f : ℂ → ℝ≥0∞, (∀ z,f z≠⊤) ∧ ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (f z).toReal) ∧
      markedExpectedSpectrum (((circularGaussian σ).prod ν).map addScalarMatrix) H=volume.withDensity f := by
  let μ := markedExpectedSpectrum ν H
  let : IsFiniteMeasure μ := isFiniteMeasure_markedExpectedSpectrum ν hH hM hBound
  refine ⟨gaussianTranslatedDensity μ σ,gaussianTranslatedDensity_ne_top μ hσ,
    contDiff_gaussianTranslatedDensity_toReal μ hσ,?_⟩
  rw [markedExpectedSpectrum_scalarShift_eq_map ν σ hH hShift,gaussianTranslation_eq_withDensity μ hσ]

/-- A mark of the shifted matrix is invariant under the simultaneous
translation of its matrix and eigenvalue. -/
noncomputable def shiftedEigenvalueMark (H : BandMatrix W ℓ → ℝ≥0∞)
    (p : ℂ × BandMatrix W ℓ) : ℝ≥0∞ := H (p.2-p.1 • 1)

theorem measurable_shiftedEigenvalueMark {H : BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    Measurable (shiftedEigenvalueMark H) := by
  unfold shiftedEigenvalueMark
  have h : Continuous (fun p : ℂ × BandMatrix W ℓ ↦ p.2-p.1 • (1:BandMatrix W ℓ)) :=
    continuous_snd.sub (continuous_fst.smul continuous_const)
  exact hH.comp h.measurable

private theorem shiftedEigenvalueMark_addScalar (H : BandMatrix W ℓ → ℝ≥0∞) (A : BandMatrix W ℓ) (z t : ℂ) :
    shiftedEigenvalueMark H (z+t,addScalarMatrix (t,A))=shiftedEigenvalueMark H (z,A) := by
  unfold shiftedEigenvalueMark addScalarMatrix
  simp only [add_smul]
  congr 1
  abel

/-- Smooth finite mean density for any bounded measurable mark of the
shifted matrix, on either a ring or an open chain. -/
theorem exists_smooth_markedDensity_ring_open (hW : 0<W) (hℓ : 0<ℓ)
    {H : BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) {M : ℝ≥0∞} (hM : M≠⊤)
    (hBound : ∀ A,H A≤M) :
    (∃ f : ℂ → ℝ≥0∞, (∀ z,f z≠⊤) ∧ ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (f z).toReal) ∧
      markedExpectedSpectrum (matrixLaw W ℓ) (shiftedEigenvalueMark H)=volume.withDensity f) ∧
    (∃ f : ℂ → ℝ≥0∞, (∀ z,f z≠⊤) ∧ ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (f z).toReal) ∧
      markedExpectedSpectrum (openMatrixLaw W ℓ) (shiftedEigenvalueMark H)=volume.withDensity f) := by
  constructor
  · rw [matrixLaw_eq_map_independentTraceShift hW hℓ]
    exact exists_smooth_markedDensity_scalarShift (centeredRingLaw W ℓ) (traceShiftVariance_pos hW hℓ)
      (measurable_shiftedEigenvalueMark hH) hM (fun p ↦ hBound _) (shiftedEigenvalueMark_addScalar H)
  · rw [openMatrixLaw_eq_map_independentTraceShift hW hℓ]
    exact exists_smooth_markedDensity_scalarShift (centeredOpenLaw W ℓ) (traceShiftVariance_pos hW hℓ)
      (measurable_shiftedEigenvalueMark hH) hM (fun p ↦ hBound _) (shiftedEigenvalueMark_addScalar H)

end NHBandPoisson
