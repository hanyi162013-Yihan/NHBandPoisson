module

public import NHBandPoisson.PoissonTailSampleMean
public import NHBandPoisson.PoissonTailDirectionMean

/-! A uniform disk estimate for the five terms controlling the
derivative tail. All constants are independent of the disk radius. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeAggregate_disk_le (hW : 0<W) (z : ℂ) (r : ℝ) :
    (∫⁻ p in openSpectralDiskEvent z r,openSpectralAggregateRowMark p ∂openSpectralCountingLaw W n) ≤
      ENNReal.ofReal ((1/Real.pi)*((W*n:ℕ):ℝ))*volume (ball z r) := by
  have h := lintegral_poissonRimMark_le hW (Finset.univ : Finset (Site W n)) z r
  simp_rw [poissonSampleMark_sum] at h
  refine h.trans_eq ?_
  rw [Finset.card_univ,card_site,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  ac_rfl

private theorem probeTail_bound_add {x y V : ℝ≥0∞} {C D M : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hx : x ≤ ENNReal.ofReal (C*M) * V) (hy : y ≤ ENNReal.ofReal (D*M) * V) :
    x+y ≤ ENNReal.ofReal ((C+D)*M) * V := by
  refine (add_le_add hx hy).trans_eq ?_
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),add_mul C]

theorem probeTailEnvelope_disk (hW : 0<W) (hn : 0<n)
    {z : ℂ} {r δ C D E : ℝ} {M : ℕ} (hC : 0≤C) (hD : 0≤D) (hE : 0≤E)
    (hM : M≤n) (hInv : OpenSecondInverseMarkBound δ C M) (hB : ball z r ⊆ bulk δ)
    (hd : ∀ w ∈ ball z r, finiteOpenDensity W n w ≤ ENNReal.ofReal D)
    (he : ∀ i : Site W n,∀ w ∈ ball z r,
      (∫⁻ A,ENNReal.ofReal (probeTailCost i.1 (pinnedRowCandidate A w i))
        ∂openMatrixLaw W n) ≤ ENNReal.ofReal E) :
    (∫⁻ p in openSpectralDiskEvent z r,probeTailEnvelope p ∂openSpectralCountingLaw W n) ≤
      ENNReal.ofReal ((C+1/Real.pi+E+E+2*D)*((W*n:ℕ):ℝ)) * volume (ball z r) := by
  have hx := lintegral_poissonSample_inverse_le hC hInv hW hn hM hB
  have hy := probeAggregate_disk_le (n:=n) hW z r
  have hu := probeSampleCost_disk hW hE he
  have hv := probeSampleDirection_disk_le hW hn hD hd
  have hm : Measurable (fun p : OpenSpectralSample W n ↦ ENNReal.ofReal (probeSampleCost p)) :=
    measurable_probeSampleCost.ennreal_ofReal
  have ht : Measurable (fun p : OpenSpectralSample W n ↦ ENNReal.ofReal (probeSampleCost (probeTranspose p))) :=
    hm.comp measurable_probeTranspose
  have hl : Measurable (fun p : OpenSpectralSample W n ↦ ENNReal.ofReal (probeSampleDirection p)) :=
    measurable_probeSampleDirection.ennreal_ofReal
  have hl' : Measurable (fun p : OpenSpectralSample W n ↦ ENNReal.ofReal (probeSampleDirection (probeTranspose p))) :=
    hl.comp measurable_probeTranspose
  unfold probeTailEnvelope
  rw [lintegral_add_right _ hl',lintegral_add_right _ ht,lintegral_add_right _ hm,
    lintegral_add_right _ measurable_openSpectralAggregateRowMark,probeTranspose_disk z r hl,probeTranspose_disk z r hm]
  have h0 : 0 ≤ ((W*n:ℕ):ℝ) := Nat.cast_nonneg _
  have h₁ := probeTail_bound_add hC (by positivity) h0 hx hy
  have h₂ := probeTail_bound_add (by positivity) hE h0 h₁ hu
  have h₃ := probeTail_bound_add (by positivity) hE h0 h₂ hu
  exact probeTail_bound_add (by positivity) (by positivity) h0 h₃ hv

theorem probeDerivativeShare_disk (hW : 0<W) (hn : W≤n) {z : ℂ} {r K B η : ℝ}
    (hB : 1≤B) (hη : B⁻¹*K ≤ η)
    (h : (∫⁻ p in openSpectralDiskEvent z r,probeTailEnvelope p ∂openSpectralCountingLaw W n) ≤
      ENNReal.ofReal (K*((W*n:ℕ):ℝ)) * volume (ball z r)) :
    (∫⁻ p in openSpectralDiskEvent z r,poissonDerivativeShare p (probeTailThreshold B)
      ∂openSpectralCountingLaw W n) ≤ ENNReal.ofReal (η*((W*n:ℕ):ℝ)) * volume (ball z r) := by
  have hb : 0<B := by linarith
  refine (lintegral_mono_ae (ae_restrict_of_ae (ae_probeDerivativeShare_le hW hn hB))).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← mul_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))) _

end NHBandPoisson

