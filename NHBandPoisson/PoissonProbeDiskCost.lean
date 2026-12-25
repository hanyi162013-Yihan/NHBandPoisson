module

public import NHBandPoisson.PoissonProbeSupremum

/-! Disk integration of row-dependent observables under the marked
spectral law. This keeps the average over rows in Step 3 of Section 7.2. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

def poissonSampleRowCost (H : Site W n → ℂ × BandMatrix W n → ℝ≥0∞)
    (p : OpenSpectralSample W n) :=
  ∑ i, ENNReal.ofReal (poissonSampleMark p i) * H i (orderedEigenvalues p.1 p.2,p.1)

theorem measurable_poissonSampleRowCost {H : Site W n → ℂ × BandMatrix W n → ℝ≥0∞}
    (hH : ∀ i, Measurable (H i)) : Measurable (poissonSampleRowCost H) := by
  have hz : Measurable (fun p : OpenSpectralSample W n ↦ orderedEigenvalues p.1 p.2) :=
    measurable_from_prod_countable_left (fun j ↦ measurable_orderedEigenvalues.eval (a:=j))
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (ENNReal.measurable_ofReal.comp (measurable_poissonSampleMark i)).mul
      ((hH i).comp (hz.prodMk measurable_fst))

theorem lintegral_poissonSampleRowCost (hW : 0 < W) (z : ℂ) (r : ℝ)
    {H : Site W n → ℂ × BandMatrix W n → ℝ≥0∞} (hH : ∀ i, Measurable (H i)) :
    (∫⁻ p in openSpectralDiskEvent z r, poissonSampleRowCost H p ∂openSpectralCountingLaw W n) =
      ∫⁻ v in ball z r, ∑ i, boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (H i) v := by
  let P : BoxEntrySupport W n := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let G (i : Site W n) := (Prod.fst ⁻¹' ball z r).indicator (H i)
  have hg (i : Site W n) : Measurable (G i) := (hH i).indicator (measurable_fst measurableSet_ball)
  rw [lintegral_poissonSampleDisk z r (measurable_poissonSampleRowCost hH)]
  calc
    _ = ∫⁻ X, ∑ i, boxRowMarkedSpectralSum P i (G i) X ∂openMatrixLaw W n := by
      apply lintegral_congr
      intro X
      unfold boxRowMarkedSpectralSum
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : orderedEigenvalues X j ∈ ball z r
      · rw [indicator_of_mem (show (X,j) ∈ openSpectralDiskEvent z r from h)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [G,poissonSampleMark_ofReal]
          rw [indicator_of_mem (show (orderedEigenvalues X j,X) ∈ Prod.fst ⁻¹' ball z r from h)]
      · rw [indicator_of_notMem (show (X,j) ∉ openSpectralDiskEvent z r from h)]
        simp [G,h]
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ ↦ measurable_boxRowMarkedSpectralSum P i (hg i)),
        lintegral_finsetSum _ (fun i _ ↦ measurable_boxRowMarkedDensity P i (hH i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_openRowMarkedSpectralSum hW i (hg i)]
      unfold G
      rw [boxRowMarkedDensity_first_indicator,lintegral_indicator measurableSet_ball]

theorem lintegral_poissonSampleRowCost_le (hW : 0 < W) {z : ℂ} {r δ E : ℝ}
    (hz : ball z r ⊆ bulk δ)
    {H : Site W n → ℂ × BandMatrix W n → ℝ≥0∞} (hH : ∀ i, Measurable (H i))
    (h : ∀ v ∈ bulk δ, (∑ i, boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (H i) v) ≤
      ENNReal.ofReal (E * ((W*n:ℕ):ℝ))) :
    (∫⁻ p in openSpectralDiskEvent z r, poissonSampleRowCost H p ∂openSpectralCountingLaw W n) ≤
      ENNReal.ofReal (E * ((W*n:ℕ):ℝ)) * volume (ball z r) := by
  rw [lintegral_poissonSampleRowCost hW z r hH,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := ball z r) measurableSet_ball] with v hv
  exact h v (hz hv)

theorem poissonProbe_rowSum_le {H : Site W n → ℂ × BandMatrix W n → ℝ≥0∞} {E : ℝ}
    {z : ℂ} (h : ∀ i, boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (H i) z ≤
      ENNReal.ofReal E) :
    (∑ i, boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (H i) z) ≤
      ENNReal.ofReal (E * ((W*n:ℕ):ℝ)) := by
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_site,mul_comm E,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

end NHBandPoisson
