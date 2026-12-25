module

public import NHBandPoisson.PoissonTailSample

/-! The change of mark measure in (7.1), with the two exceptional
aggregate-mark events and the derivative test in a single inequality. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeTailEnvelope (p : OpenSpectralSample W n) : ℝ≥0∞ :=
  (openSpectralAggregateRowMark p)⁻¹ + openSpectralAggregateRowMark p +
    ENNReal.ofReal (probeSampleCost p) + ENNReal.ofReal (probeSampleCost (probeTranspose p)) +
    ENNReal.ofReal (probeSampleDirection (probeTranspose p))

theorem probeDerivativeShare_le (hW : 0<W) (hn : W≤n) (p : OpenSpectralSample W n)
    (h : (orderedEigenvalues p.1 p.2,p.1) ∈ boxSpectralRegularSet W n)
    (h0 : openSpectralAggregateRowMark p ≠ 0) {B : ℝ} (hB : 1≤B) :
    poissonDerivativeShare p (probeTailThreshold B) ≤ ENNReal.ofReal B⁻¹ * probeTailEnvelope p := by
  let Γ := ∑ i,poissonSampleMark p i
  let Y := poissonDerivativeWeight p (probeTailThreshold B)
  let X := probeSampleCost p
  let Z := probeSampleCost (probeTranspose p)
  let U := probeSampleDirection (probeTranspose p)
  have hΓ : 0<Γ := ENNReal.ofReal_pos.mp (by rw [poissonSampleMark_sum]; exact pos_iff_ne_zero.mpr h0)
  have hb : 0<B := by linarith
  have hx : 0≤X := probeSampleCost_nonneg _
  have hz : 0≤Z := probeSampleCost_nonneg _
  have hu : 0≤U := probeDirectionCost_nonneg _
  have hy : Y / Γ ≤ 1 := (div_le_one hΓ).mpr
    (Finset.sum_le_sum fun i _ ↦ probeDiscarded_le (s:=probeTailThreshold B * W)
      (show 0 ≤ poissonSampleMark p i from poissonOpenMark_nonneg _ _ i))
  have he : probeTailEnvelope p = ENNReal.ofReal (Γ⁻¹ + Γ + X + Z + U) := by
    rw [ENNReal.ofReal_add (by positivity) hu,ENNReal.ofReal_add (by positivity) hz,
      ENNReal.ofReal_add (by positivity) hx,ENNReal.ofReal_add (by positivity) hΓ.le,
      ENNReal.ofReal_inv_of_pos hΓ]
    unfold Γ
    rw [poissonSampleMark_sum]
    rfl
  rw [he,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (show Y / Γ ≤ _ from ?_)
  rw [le_inv_mul_iff₀ hb]
  have hb' := mul_le_mul_of_nonneg_left hy hb.le
  by_cases hg : 1 ≤ B*Γ
  · by_cases hG : Γ≤B
    · rw [← mul_div_assoc,div_le_iff₀ hΓ]
      exact (probeDiscarded_sum hW hn p h hB hΓ hg hG rfl).trans (by
        change Γ * (X+Z+U) ≤ _
        linarith only [show 0 ≤ Γ⁻¹ * Γ by positivity,sq_nonneg Γ])
    · linarith [show 0≤Γ⁻¹ by positivity]
  · have he' : B ≤ Γ⁻¹ := by rw [← one_div,le_div_iff₀ hΓ]; exact le_of_not_ge hg
    linarith

theorem ae_probeDerivativeShare_le (hW : 0<W) (hn : W≤n) {B : ℝ} (hB : 1≤B) :
    ∀ᵐ p ∂openSpectralCountingLaw W n,
      poissonDerivativeShare p (probeTailThreshold B) ≤ ENNReal.ofReal B⁻¹ * probeTailEnvelope p := by
  have hs : ∀ᵐ p ∂openSpectralCountingLaw W n,
      (orderedEigenvalues p.1 p.2,p.1) ∈ boxSpectralRegularSet W n := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      ((ae_openCharpoly_separable (ℓ:=n) hW).and (ae_openCharpoly_coprime_principalMinors hW))]
      with p hp
    exact mem_boxSpectralRegularSet_orderedEigenvalues p.1 hp.1 hp.2 p.2
  filter_upwards [hs,ae_openSpectralAggregateRowMark_ne_zero_ne_top hW] with p hp h0
  exact probeDerivativeShare_le hW hn p hp h0.1 hB

end NHBandPoisson

