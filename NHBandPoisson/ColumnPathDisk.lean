module

public import NHBandPoisson.ColumnPathTrace
public import NHBandPoisson.ColumnOpenDensity

/-! Equation (C.4) integrated on an arbitrary spectral disk. No regularity
of the conditional distribution of the left eigenline is required. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

/-- Unnormalized squared spectral-column integral inside a disk. -/
def pathColumnDisk (W : ℕ) (I : Finset (Fin n)) (z : ℂ) (r : ℝ) :=
  ∫⁻ p in openSpectralDiskEvent z r, ENNReal.ofReal (‖pathColumnTrace I p‖ ^ 2)
    ∂openSpectralCountingLaw W n

theorem ae_pathColumn_regular (hW : 0 < W) :
    ∀ᵐ p ∂openSpectralCountingLaw W n, p.1.charpoly.Separable ∧
      ∀ i, (principalMinor (shiftedBandMatrix p.1 (orderedEigenvalues p.1 p.2)) i).det ≠ 0 := by
  unfold openSpectralCountingLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_openCharpoly_separable (ℓ := n) hW),
    Measure.quasiMeasurePreserving_fst.ae (ae_openCharpoly_coprime_principalMinors (ℓ := n) hW)]
      with p hs hc
  refine ⟨hs, fun i ↦ ?_⟩
  exact (eval_principalMinor_charpoly_ne_zero_iff p.1 i _).mp
    ((mem_boxSpectralRegularSet_orderedEigenvalues p.1 hs hc p.2).2.2 i)

theorem pathColumnDisk_le (hW : 0 < W) (I : Finset (Fin n)) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    pathColumnDisk W I z r ≤ ENNReal.ofReal (3 * (W : ℝ) ^ 2 * (I.card : ℝ) ^ 2 * r ^ 2) := by
  let S : Finset (Site W n) := I ×ˢ Finset.univ
  let K := 3 * (W : ℝ) * I.card
  have hK : 0 ≤ K := by unfold K; positivity
  let f (p : OpenSpectralSample W n) := ENNReal.ofReal (∑ i ∈ S, poissonSampleMark p i)
  calc
    _ ≤ ∫⁻ p in openSpectralDiskEvent z r, ENNReal.ofReal K * f p ∂openSpectralCountingLaw W n := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (ae_pathColumn_regular (n := n) hW)] with p hp
      dsimp only [f]
      rw [← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (pathColumnTrace_sq_le hW I p hp.2)
    _ ≤ ENNReal.ofReal K * ((S.card : ℝ≥0∞) * (ENNReal.ofReal (1/Real.pi) * volume (ball z r))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left (lintegral_poissonRimMark_le hW S z r) zero_le
    _ = _ := by
      rw [complexVolume_ball_eq_ofReal z hr.le, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hK]
      congr 1
      simp only [S,K,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul]
      field_simp

theorem pathColumnDisk_ne_top (hW : 0 < W) (I : Finset (Fin n)) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    pathColumnDisk W I z r ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (pathColumnDisk_le hW I z hr)

theorem pathColumn_integrable (hW : 0 < W) (I : Finset (Fin n)) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun p ↦ ‖pathColumnTrace I p‖ ^ 2) (openSpectralDiskEvent z r)
      (openSpectralCountingLaw W n) := by
  exact ⟨((measurable_pathColumnTrace I).norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr
      (pathColumnDisk_ne_top hW I z hr).lt_top⟩

theorem pathColumnDisk_toReal (hW : 0 < W) (I : Finset (Fin n)) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    (pathColumnDisk W I z r).toReal =
      ∫ p in openSpectralDiskEvent z r, ‖pathColumnTrace I p‖ ^ 2 ∂openSpectralCountingLaw W n := by
  rw [pathColumnDisk, ← ofReal_integral_eq_lintegral_ofReal (pathColumn_integrable hW I z hr)
    (ae_of_all _ fun _ ↦ sq_nonneg _), ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

theorem pathColumnDisk_full (hW : 0 < W) (hn : 0 < n) (z : ℂ) (r : ℝ) :
    (pathColumnDisk W (Finset.univ : Finset (Fin n)) z r).toReal =
      ((W * n : ℕ) : ℝ) * ∫ w in ball z r, (finiteOpenDensity W n w).toReal := by
  have he : pathColumnDisk W (Finset.univ : Finset (Fin n)) z r =
      expectedSpectrum (openMatrixLaw W n) (ball z r) := by
    rw [pathColumnDisk,lintegral_congr_ae (g := fun _ ↦ 1) (by
      filter_upwards [ae_restrict_of_ae (ae_pathColumn_regular (n := n) hW)] with p hp
      have ht := pathColumnTrace_compl Finset.univ p hp.1
      have h : pathColumnTrace Finset.univ p = 1 := by
        simpa [show pathColumnTrace ∅ p = 0 by simp [pathColumnTrace]] using ht
      simp [h]), lintegral_poissonSampleDisk z r measurable_const,
      expectedSpectrum_apply_eq_expected_count _ measurableSet_ball]
    apply lintegral_congr
    intro A
    classical
    simp only [Set.indicator_apply,openSpectralDiskEvent,Set.mem_ofPred_eq,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one,eigenvalueCountIn,ENNReal.ofReal_natCast]
  have hm : Measurable (finiteOpenDensity W n) := (measurable_gaussianSpectrumDensity _ _).const_mul _
  rw [he,expectedSpectrum_openMatrixLaw_apply hW hn measurableSet_ball,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,← integral_toReal
    hm.aemeasurable
    (ae_of_all _ fun w ↦ (finiteOpenDensity_ne_top hW hn w).lt_top)]

end NHBandPoisson
