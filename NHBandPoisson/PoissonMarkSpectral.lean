module

public import NHBandPoisson.PoissonNearRetention
public import NHBandPoisson.OpenSpectralInverseMoment
public import NHBandPoisson.OpenMultipleHitCompanion

/-! Section 7.3, Step 5. Two bounds in the ordinary path spectral
counting measure. Each rim row contributes at most the area divided by π.
The inverse of the total mark is controlled by the earlier second-moment
theorem. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {W l : ℕ}

def poissonSampleMark (p : OpenSpectralSample W l) (i : Site W l) : ℝ :=
  poissonOpenMark p.1 (orderedEigenvalues p.1 p.2) i

theorem measurable_poissonSampleMark (i : Site W l) :
    Measurable (fun p : OpenSpectralSample W l ↦ poissonSampleMark p i) := by
  have hz : Measurable (fun p : OpenSpectralSample W l ↦ orderedEigenvalues p.1 p.2) :=
    measurable_from_prod_countable_left (fun j ↦ measurable_orderedEigenvalues.eval (a:=j))
  let e : OpenRowColumns i ↪ Site W l := Function.Embedding.subtype _
  exact ((measurable_gaussianRowSpectralMark i e).comp (measurable_fst.prodMk hz)).ennreal_toReal

theorem poissonSampleMark_ofReal (p : OpenSpectralSample W l) (i : Site W l) :
    ENNReal.ofReal (poissonSampleMark p i)=gaussianRowSpectralMark W p.1 (orderedEigenvalues p.1 p.2)
      i (Function.Embedding.subtype (fun j ↦ OpenAdjacent i.1 j.1)) := by
  unfold poissonSampleMark poissonOpenMark
  exact ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem poissonSampleMark_sum (p : OpenSpectralSample W l) :
    ENNReal.ofReal (∑ i,poissonSampleMark p i)=openSpectralAggregateRowMark p := by
  rw [ENNReal.ofReal_sum_of_nonneg (f:=poissonSampleMark p) fun i _ ↦ poissonOpenMark_nonneg _ _ i]
  exact Finset.sum_congr rfl (fun i _ ↦ poissonSampleMark_ofReal p i)

theorem measurableSet_poissonSampleDisk (z : ℂ) (r : ℝ) :
    MeasurableSet (openSpectralDiskEvent (W:=W) (ℓ:=l) z r) := by
  have hz : Measurable (fun p : OpenSpectralSample W l ↦ orderedEigenvalues p.1 p.2) :=
    measurable_from_prod_countable_left (fun j ↦ measurable_orderedEigenvalues.eval (a:=j))
  exact hz measurableSet_ball

theorem lintegral_poissonSampleDisk (z : ℂ) (r : ℝ) {F : OpenSpectralSample W l→ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ p in openSpectralDiskEvent z r,F p ∂openSpectralCountingLaw W l) =
      ∫⁻ A,∑ j,(openSpectralDiskEvent z r).indicator F (A,j) ∂openMatrixLaw W l := by
  rw [← lintegral_indicator (measurableSet_poissonSampleDisk z r),
    openSpectralCountingLaw,lintegral_prod _ (hF.indicator (measurableSet_poissonSampleDisk z r)).aemeasurable]
  apply lintegral_congr
  intro A
  rw [lintegral_count,tsum_fintype]

theorem poisson_openRow_density_le (i : Site W l) (z : ℂ) :
    boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (fun _ ↦ 1) z≤
      ENNReal.ofReal (1/Real.pi) := by
  let P : BoxEntrySupport W l := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let μ := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let a (x : BoxRowExterior P i→ℂ) := Real.exp (-‖z‖^2/(2*(exteriorRowComponentVariance P z i x:ℝ)))
  unfold boxRowMarkedDensity gaussianRowMarkedIntensity
  simp only [lintegral_const,measure_univ,mul_one]
  change (∫⁻ x,ENNReal.ofReal (a x/Real.pi) ∂μ)≤_
  refine le_trans (b:=∫⁻ _x,ENNReal.ofReal (1/Real.pi) ∂μ) ?_
    (by rw [lintegral_const,measure_univ,mul_one])
  apply lintegral_mono
  intro x
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) Real.pi_pos.le)

theorem lintegral_poissonSampleMark_le (hW : 0<W) (i : Site W l) (z : ℂ) (r : ℝ) :
    (∫⁻ p in openSpectralDiskEvent z r,ENNReal.ofReal (poissonSampleMark p i)
      ∂openSpectralCountingLaw W l)≤ENNReal.ofReal (1/Real.pi)*volume (ball z r) := by
  let P : BoxEntrySupport W l := fun p ↦ OpenAdjacent p.1.1 p.2.1
  classical
  let H : ℂ × BandMatrix W l→ℝ≥0∞ := (Prod.fst ⁻¹' ball z r).indicator (fun _ ↦ 1)
  have hH : Measurable H := measurable_const.indicator (measurable_fst measurableSet_ball)
  have hm : Measurable (fun p ↦ ENNReal.ofReal (poissonSampleMark p i)) :=
    ENNReal.measurable_ofReal.comp (measurable_poissonSampleMark i)
  rw [lintegral_poissonSampleDisk z r hm]
  refine le_trans (b:=∫⁻ A,boxRowMarkedSpectralSum P i H A ∂openMatrixLaw W l) ?_ ?_
  · apply le_of_eq
    apply lintegral_congr
    intro A
    unfold boxRowMarkedSpectralSum
    apply Finset.sum_congr rfl
    intro j _
    simp only [H,indicator_apply,openSpectralDiskEvent,mem_ofPred_eq,mem_preimage,
      poissonSampleMark_ofReal,mul_ite,mul_one,mul_zero]
    rfl
  · rw [lintegral_openRowMarkedSpectralSum hW i hH]
    unfold H
    rw [boxRowMarkedDensity_first_indicator,lintegral_indicator measurableSet_ball,
      ← setLIntegral_const]
    exact lintegral_mono (poisson_openRow_density_le i)

theorem lintegral_poissonRimMark_le (hW : 0<W) (rim : Finset (Site W l)) (z : ℂ) (r : ℝ) :
    (∫⁻ p in openSpectralDiskEvent z r,ENNReal.ofReal (∑ i ∈ rim,poissonSampleMark p i)
      ∂openSpectralCountingLaw W l)≤(rim.card:ℝ≥0∞)*(ENNReal.ofReal (1/Real.pi)*volume (ball z r)) := by
  have he (p : OpenSpectralSample W l) :
      ENNReal.ofReal (∑ i ∈ rim,poissonSampleMark p i)=∑ i ∈ rim,ENNReal.ofReal (poissonSampleMark p i) :=
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ poissonOpenMark_nonneg _ _ i
  simp_rw [he]
  have hm (i : Site W l) : Measurable (fun p ↦ ENNReal.ofReal (poissonSampleMark p i)) :=
    ENNReal.measurable_ofReal.comp (measurable_poissonSampleMark i)
  rw [lintegral_finsetSum _ fun i _ ↦ hm i]
  exact (Finset.sum_le_sum fun i _ ↦ lintegral_poissonSampleMark_le hW i z r).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul])

theorem lintegral_poissonSample_inverse_le {δ C : ℝ} {M : ℕ} (hC : 0≤C)
    (hMoment : OpenSecondInverseMarkBound δ C M)
    (hW : 0<W) (hl : 0<l) (hlM : M≤l) {z : ℂ} {r : ℝ} (hB : ball z r⊆bulk δ) :
    (∫⁻ p in openSpectralDiskEvent z r,(openSpectralAggregateRowMark p)⁻¹
      ∂openSpectralCountingLaw W l)≤ENNReal.ofReal (C*((W*l:ℕ):ℝ))*volume (ball z r) := by
  have h : ∀ᵐ w ∂(volume : Measure ℂ).restrict (ball z r),
      openSecondInverseMarkDensity W l w≤ENNReal.ofReal C := by
    filter_upwards [ae_restrict_of_ae (hMoment _ _ hW hlM),ae_restrict_mem measurableSet_ball]
      with w hw hw'
    exact hw (hB hw')
  rw [lintegral_openSpectralAggregateRowMark_inv hW hl z r]
  refine (mul_le_mul_of_nonneg_left (lintegral_mono_ae h) (show 0≤((W*l:ℕ):ℝ≥0∞) from bot_le)).trans_eq ?_
  rw [lintegral_const,Measure.restrict_apply_univ,ENNReal.ofReal_mul hC,ENNReal.ofReal_natCast]
  ac_rfl

end NHBandPoisson
