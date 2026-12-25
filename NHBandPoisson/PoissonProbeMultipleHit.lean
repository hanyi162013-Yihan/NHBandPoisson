module

public import NHBandPoisson.PoissonProbeLoss

/-! Lemma 6.2(i) from the derivative tail and the exceptional mass in
the replacement-row tests. Only the original inverse-mark moment is
needed to transfer the latter estimate to unweighted spectral counts. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

theorem poissonProbe_multipleHit_bound (hW : 0 < W) (hn : 0 < n)
    {δ C α A c a η ξ r : ℝ} {M : ℕ} (hC : 0 ≤ C) (hα : 0 < α) (hA : 0 < A)
    (hc : 0 < c) (ha : 0 < a) (hη : 0 ≤ η) (hξ : 0 ≤ ξ) (hr : 0 < r)
    (hsize : r * Real.sqrt ((W*n:ℕ):ℝ) ≤ poissonProbeScale α A c)
    (hmom : OpenSecondInverseMarkBound δ C M) (hM : M ≤ n)
    {z : ℂ} (hz : ball z r ⊆ bulk δ)
    {F : OpenSpectralSample W n → ℝ≥0∞} (hF : Measurable F)
    (hbad : ∀ᵐ p ∂(openSpectralCountingLaw W n).restrict (openSpectralDiskEvent z r),
      ENNReal.ofReal (poissonMissingProbeWeight p α A) ≤ F p)
    (hprobe : (∫⁻ p in openSpectralDiskEvent z r, F p ∂openSpectralCountingLaw W n) ≤
      ENNReal.ofReal (η * ((W*n:ℕ):ℝ)) * volume (ball z r))
    (hder : (∫⁻ p in openSpectralDiskEvent z r, poissonDerivativeShare p c ∂openSpectralCountingLaw W n) ≤
      ENNReal.ofReal (ξ * ((W*n:ℕ):ℝ)) * volume (ball z r)) :
    expectedOpenDiskMultipleHit W n z r ≤ (a*C + 1/a*η + ξ) * ((W*n:ℕ):ℝ) * (Real.pi*r^2) := by
  let μ := openSpectralCountingLaw W n
  let U := openSpectralDiskEvent (W := W) (ℓ := n) z r
  let S := openSpectralDiskMultipleHitEvent (W := W) (ℓ := n) z r
  have hS : MeasurableSet S := measurableSet_openSpectralDiskMultipleHitEvent z r
  have hs : S ⊆ U := fun _ hp ↦ hp.1
  have hsep : ∀ᵐ p ∂μ, p.1.charpoly.Separable :=
    Measure.quasiMeasurePreserving_fst.ae (ae_openCharpoly_separable hW)
  have h₁ := lintegral_poissonSample_inverse_le hC hmom hW hn hM hz
  have hsum : μ S ≤ ∫⁻ p in U, ENNReal.ofReal a * (openSpectralAggregateRowMark p)⁻¹ +
      ENNReal.ofReal (1/a) * F p + poissonDerivativeShare p c ∂μ := by
    calc
      μ S = ∫⁻ p in U, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂μ := by
        rw [lintegral_indicator_const hS, one_mul, Measure.restrict_apply hS, inter_eq_self_of_subset_left hs]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hbad,ae_restrict_of_ae hsep,
          ae_restrict_of_ae (ae_openSpectralAggregateRowMark_ne_zero_ne_top hW)] with p hf hp hg
        by_cases h : p ∈ S
        · rw [indicator_of_mem h]
          exact (poissonProbe_loss_of_multiple hW hn hα hA ha hc hsize p hp hg.1 h).trans
            (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf zero_le)) le_rfl)
        · rw [indicator_of_notMem h]
          exact zero_le
  have hmf : Measurable (fun p ↦ ENNReal.ofReal (1/a) * F p) := measurable_const.mul hF
  rw [lintegral_add_right _ (measurable_poissonDerivativeShare c),lintegral_add_right _ hmf,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsum
  have h := hsum.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ zero_le)
    (mul_le_mul_of_nonneg_left hprobe zero_le)) hder)
  unfold μ S at h
  rw [openSpectralCountingLaw_multipleHitEvent,
    ← mul_assoc, ← mul_assoc (ENNReal.ofReal (1/a)), ← add_mul, ← add_mul,
    ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),complexVolume_ball_eq_ofReal z hr.le,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h).trans_eq (by ring)

theorem openNearMultipleHit_of_row_tests (hprobe : PoissonProbeTail)
    (hder : PoissonOpenDerivativeTail) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    OpenNearMultipleHit δ := by
  intro ε hε
  have hδ₂ : 0 < δ / 2 := by positivity
  have hδ₂' : δ / 2 < 1 := by linarith
  obtain ⟨C,hC,_,_,M,hM,hInv,_⟩ := exists_secondInverseMarkBounds hδ₂ hδ₂'
  let a := ε / (3 * (C + 1))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨α,hα,A,hA,N,hN⟩ := hprobe (δ/2) hδ₂ hδ₂' (a * ε / 3) (by positivity)
  obtain ⟨c,hc,L,hL⟩ := hder (δ/2) hδ₂ hδ₂' (ε / 3) (by positivity)
  refine ⟨poissonProbeScale α A c, poissonProbeScale_pos hα hA hc, max M (max N L), ?_⟩
  intro W n hw hn hn' z r hr hz hsize
  have hW : 0 < W := by omega
  obtain ⟨F,hF,hbad,hf⟩ := hN W n (by omega) hW hn hn' z r hr hz
  have ht := hL W n (by omega) hW hn hn' z r hr hz
  refine (poissonProbe_multipleHit_bound hW (hW.trans_le hn) hC hα hA hc ha
    (by positivity) (by positivity) hr hsize hInv (by omega) hz hF hbad hf ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₁ : a * (C + 1) = ε / 3 := by unfold a; field_simp
  have h₂ : 1 / a * (a * ε / 3) = ε / 3 := by field_simp
  linarith

end NHBandPoisson
