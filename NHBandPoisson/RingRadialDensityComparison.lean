module

public import NHBandPoisson.RingProfileMomentIntensity
public import NHBandPoisson.BoxMarkedRadialMass
public import NHBandPoisson.RingPinnedDensity
public import NHBandPoisson.PinnedSpectralCoordinate

/-! Compare the radial spectral tail with the usual finite-ring density. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 1000000 in
theorem lintegral_ringMarkedDensity_one_mul_test_eq_gamma (hW : 0<W) (hℓ : 4≤ℓ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, boxMarkedDensity (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) (fun _ ↦ 1) z*f z)=
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)),
        gammaAdjugateMark Adjacent A (orderedEigenvalues A j)*f (orderedEigenvalues A j) ∂matrixLaw W ℓ) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ Adjacent p.1.1 p.2.1
  let μ := matrixLaw W ℓ
  let H (p : ℂ × BandMatrix W ℓ) := f p.1
  let d := (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)
  have hH : Measurable H := hf.comp measurable_fst
  have hMark (z : ℂ) : boxMarkedDensity P (fun _ ↦ 1) z*f z=boxMarkedDensity P H z := by
    unfold boxMarkedDensity
    rw [mul_assoc,Finset.sum_mul]
    apply congrArg (fun r : ℝ≥0∞ ↦ d*r)
    apply Finset.sum_congr rfl
    intro i _
    simpa only [one_mul] using
      (boxRowMarkedDensity_mul_spectralTest P i (H := fun _ ↦ 1) measurable_const f hf z μ
        (matrixLaw_eq_map_splitBoxRow W ℓ i)).symm
  change (∫⁻ z, boxMarkedDensity P (fun _ ↦ 1) z*f z)=_
  simp_rw [hMark]
  rw [← lintegral_ringMarkedSpectralSum hW hH]
  have hTerm (j : Fin (Fintype.card (Site W ℓ))) : Measurable (fun A : BandMatrix W ℓ ↦
      gammaAdjugateMark Adjacent A (orderedEigenvalues A j)*f (orderedEigenvalues A j)) := by
    have hE := measurable_orderedEigenvalues.eval (a := j)
    exact ((measurable_gammaAdjugateMark Adjacent).comp (hE.prodMk measurable_id)).mul (hf.comp hE)
  rw [← lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun j _ ↦ hTerm j))]
  apply lintegral_congr_ae
  filter_upwards [ae_charpoly_separable (ℓ:=ℓ) hW,ae_charpoly_coprime_principalMinors hW hℓ] with A hS hC
  let Z (j : Fin (Fintype.card (Site W ℓ))) := orderedEigenvalues A j
  let E (i : Site W ℓ) : AdjacentRowColumns Adjacent i ↪ Site W ℓ :=
    Function.Embedding.subtype (fun x : Site W ℓ ↦ Adjacent i.1 x.1)
  change d*(∑ i, ∑ j, gaussianRowSpectralMark W A (Z j) i (E i)*f (Z j))=
    d*(∑ j, gammaAdjugateMark Adjacent A (Z j)*f (Z j))
  apply congrArg (fun x : ℝ≥0∞ ↦ d*x)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  change boxTotalSpectralMark Adjacent A (Z j)*f (Z j)=_
  have h := mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j
  rw [boxTotalSpectralMark_eq_gammaAdjugateMark Adjacent hW A (Z j) h.2.1
    (fun i ↦ (eval_principalMinor_charpoly_ne_zero_iff A i (Z j)).mp (h.2.2 i))]

set_option maxHeartbeats 1000000 in
theorem exists_lintegral_ringMarkedDensity_one_le_finiteRingDensity (p : ℕ) (δ : ℝ)
    (hδ : 0<δ) (hδ' : δ<1) :
    ∃ (C : ℝ) (W₀ : ℕ), 0<C ∧ 4≤W₀ ∧
      ∀ n k : ℕ, W₀≤n+2 → 4≤k+1 → k+1≤(n+2)^p →
        ∀ {f : ℂ → ℝ≥0∞}, Measurable f → (∀ z, z∉bulk δ → f z=0) →
        (∫⁻ z, boxMarkedDensity
          (fun p : Site (n+2) (k+1) × Site (n+2) (k+1) ↦ Adjacent p.1.1 p.2.1) (fun _ ↦ 1) z*f z)≤
          ENNReal.ofReal C*(∫⁻ z, finiteRingDensity (n+2) (k+1) z*f z) := by
  obtain ⟨C,W₀,hC,hW₀,hMoment⟩ := exists_lintegral_expMaxIncrement_counting_le p δ hδ hδ'
  refine ⟨4*C,W₀,by positivity,hW₀,?_⟩
  intro n k hW hLen hPoly f hf hSupp
  let i : Site (n+2) (k+1) := (0,0)
  let μ := rightEigenpairCountingMeasure (n+2) (k+1)
  let B (e : EigenpairMark (n+2) (k+1)) :=
    ENNReal.ofReal (Real.exp (maxRingLogMassIncrement (pinnedVector i (pinnedCoordinates i e))))*f e.1
  have hB : Measurable B := (ENNReal.measurable_ofReal.comp
    ((measurable_maxRingLogMassIncrement.comp ((continuous_pinnedVector i).measurable.comp
      (measurable_pinnedCoordinates i))).exp)).mul (hf.comp measurable_fst)
  have hSupp' (z : ℂ) (hz : 1<‖z‖) : f z=0 := by
    apply hSupp
    intro h
    change ‖z‖^2≤1-δ at h
    nlinarith only [h,hz,hδ,sq_nonneg (‖z‖-1)]
  have hWp : 0<n+2 := by omega
  have hLp : 0<k+1 := by omega
  let d := ((((n+2)*(k+1):ℕ):ℝ≥0∞)⁻¹)
  rw [lintegral_ringMarkedDensity_one_mul_test_eq_gamma hWp hLen hf,
    lintegral_finiteRingDensity_mul_test_eq hWp hLp f hf,← lintegral_rightEigenpairCountingMeasure_fst hf]
  refine (mul_le_mul' (a := d) le_rfl (lintegral_gammaAdjugateMark_le hWp hLen i hf hSupp')).trans ?_
  have hScale (e : EigenpairMark (n+2) (k+1)) :
      ENNReal.ofReal (4*Real.exp (maxRingLogMassIncrement (pinnedVector i (pinnedCoordinates i e))))*f e.1=
        ENNReal.ofReal 4*B e := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),mul_assoc]
  simp_rw [hScale]
  rw [lintegral_const_mul _ hB,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  calc
    _ ≤ d*(ENNReal.ofReal 4*(ENNReal.ofReal C*(∫⁻ e, f e.1 ∂μ))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (hMoment n k hW hLen hPoly i hf hSupp))
    _ = _ := by
      change d*(ENNReal.ofReal 4*(ENNReal.ofReal C*(∫⁻ e, f e.1 ∂μ)))=
        (ENNReal.ofReal 4*ENNReal.ofReal C)*(d*(∫⁻ e, f e.1 ∂μ))
      ac_rfl

end NHBandPoisson
