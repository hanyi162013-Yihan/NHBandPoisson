module

public import NHBandPoisson.PoissonProbeExteriorLog

/-! Summation in Section 7.2, Step 3. The only inputs to the logarithmic
moment are the exterior shift estimate from Appendix C.1 and the first
moment of the derivative in (7.3). -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix Classical

namespace NHBandPoisson

variable {W n : ℕ}

def probeShiftSum (W n : ℕ) (u : ℂ) : ℝ≥0∞ :=
  ∑ i : Site W n, ∫⁻ p, ENNReal.ofReal (probeOpenShift i u p) ∂probeExteriorLaw i

def probeDerivativeSum (W n : ℕ) (u : ℂ) : ℝ≥0∞ :=
  ∑ i : Site W n, ∫⁻ p, ENNReal.ofReal (probeOpenFirstMoment i u p) ∂probeExteriorLaw i

/-- The averaged form of the last estimate in Section C.1 for short paths. -/
def PoissonOpenShiftBound : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∃ W₀ : ℕ,
    ∀ W n : ℕ, W₀ ≤ W → 1 ≤ W → W ≤ n → n ≤ W ^ 2 →
    ∀ u ∈ bulk δ, probeShiftSum W n u ≤ ENNReal.ofReal (C * ((W*n:ℕ):ℝ))

/-- First inequality in (7.3), before division by the number of sites. -/
def PoissonOpenDerivativeMean : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∃ W₀ : ℕ,
    ∀ W n : ℕ, W₀ ≤ W → 1 ≤ W → W ≤ n → n ≤ W ^ 2 →
    ∀ u ∈ bulk δ, probeDerivativeSum W n u ≤ ENNReal.ofReal (C * W * ((W*n:ℕ):ℝ))

def probeLogBase := 10 + probePinConstant * (probeGaussianUnitMean + 1)

private theorem probeLogBase_pos : 0 < probeLogBase := by
  have := probePinConstant_pos
  have := probeGaussianUnitMean_pos
  unfold probeLogBase
  positivity

private theorem probeLog_split (hW : 0 < W) (i : Site W n) (u : ℂ) (p : probeOpenExterior i) :
    ENNReal.ofReal (probeLogMajorant (probeOpenShift i u p) (probeOpenFirstMoment i u p / W)) =
      ENNReal.ofReal probeLogBase + ENNReal.ofReal (2 + probePinConstant) *
        ENNReal.ofReal (probeOpenShift i u p) + ENNReal.ofReal ((1 + probePinConstant) / W) *
        ENNReal.ofReal (probeOpenFirstMoment i u p) := by
  have h₀ := probeLogBase_pos
  have hk := probePinConstant_pos
  have hs : 0 ≤ probeOpenShift i u p := by unfold probeOpenShift probeShiftCost; positivity
  have hd : 0 ≤ probeOpenFirstMoment i u p := probeMarkedDerivativeMean_nonneg _ _ _ _
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold probeLogMajorant probeLogBase
  ring

private theorem probeOpenLog_row_le (hW : 0 < W) (i : Site W n) (z u : ℂ) :
    boxRowMarkedDensity (probeOpenSupport W n) i (poissonProbeLogAverage i u) z ≤
      ENNReal.ofReal probeLogBase + ENNReal.ofReal (2 + probePinConstant) *
        (∫⁻ p, ENNReal.ofReal (probeOpenShift i u p) ∂probeExteriorLaw i) +
      ENNReal.ofReal ((1 + probePinConstant) / W) *
        (∫⁻ p, ENNReal.ofReal (probeOpenFirstMoment i u p) ∂probeExteriorLaw i) := by
  refine (probeOpenLog_exterior hW i z u).trans_eq ?_
  simp_rw [probeLog_split hW]
  have hs := (measurable_probeOpenShift i u).ennreal_ofReal
  have hm : Measurable fun p ↦ ENNReal.ofReal probeLogBase + ENNReal.ofReal (2 + probePinConstant) *
      ENNReal.ofReal (probeOpenShift i u p) := measurable_const.add (hs.const_mul _)
  rw [lintegral_add_left hm,lintegral_add_left measurable_const,
    lintegral_const,measure_univ,mul_one,lintegral_const_mul _ hs,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem probeOpenLog_sum_le (hW : 0 < W) (n : ℕ) (z u : ℂ) :
    (∑ i : Site W n, boxRowMarkedDensity (probeOpenSupport W n) i (poissonProbeLogAverage i u) z) ≤
      ENNReal.ofReal (probeLogBase * ((W*n:ℕ):ℝ)) +
        ENNReal.ofReal (2 + probePinConstant) * probeShiftSum W n u +
        ENNReal.ofReal ((1 + probePinConstant) / W) * probeDerivativeSum W n u := by
  refine (Finset.sum_le_sum fun i _ ↦ probeOpenLog_row_le hW i z u).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_site,mul_comm probeLogBase,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  rfl

theorem poissonProbeLogBound_of_moments (hs : PoissonOpenShiftBound)
    (hd : PoissonOpenDerivativeMean) : PoissonProbeLogBound := by
  intro δ hδ hδ'
  obtain ⟨S,hS,N,hN⟩ := hs δ hδ hδ'
  obtain ⟨D,hD,M,hM⟩ := hd δ hδ hδ'
  have h₀ := probeLogBase_pos
  have hk := probePinConstant_pos
  refine ⟨probeLogBase + (2 + probePinConstant)*S + (1 + probePinConstant)*D,
    by positivity,max N M,?_⟩
  intro W n hw hW hn hn' z _ u hu
  refine (probeOpenLog_sum_le hW n z u).trans ((add_le_add (add_le_add le_rfl
    (mul_le_mul_right (hN W n (by omega) hW hn hn' u hu) _))
    (mul_le_mul_right (hM W n (by omega) hW hn hn' u hu) _)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have hw' : (0:ℝ) < W := by positivity
  field_simp

theorem openNearMultipleHit_of_moments (hs : PoissonOpenShiftBound)
    (hd : PoissonOpenDerivativeMean) (ht : PoissonOpenDerivativeTail)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) : OpenNearMultipleHit δ :=
  openNearMultipleHit_of_log_bound (poissonProbeLogBound_of_moments hs hd) ht hδ hδ'

end NHBandPoisson

