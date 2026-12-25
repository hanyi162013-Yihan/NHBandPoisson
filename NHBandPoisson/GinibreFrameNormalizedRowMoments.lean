module

public import NHBandPoisson.GinibreFrameNormalizedWeightBounds
public import NHBandPoisson.GinibreFrameShiftMomentDisintegration

/-! The row-shift moment gains one inverse width from centering the weights. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

open GinibreFrameBulkParameters

variable {δ : ℝ} {k : ℕ}

theorem lintegral_ofReal_mul_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : ∀ x, 0≤X x) (m : ℕ)
    (hI : Integrable (fun x ↦ (X x)^m) μ) {C A b : ℝ}
    (hC : 0≤C) (hb : 0≤b) (hB : (∫ x, (X x)^m ∂μ)≤C*A^m) :
    (∫⁻ x, ENNReal.ofReal ((b*X x)^m) ∂μ)≤ENNReal.ofReal C*ENNReal.ofReal ((b*A)^m) := by
  have hP (x : Ω) : ENNReal.ofReal ((b*X x)^m) = ENNReal.ofReal (b^m)*ENNReal.ofReal ((X x)^m) := by
    rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg hb _)]
  simp_rw [hP]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun x ↦ pow_nonneg (hX x) _))]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hB) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hb _),← ENNReal.ofReal_mul hC,mul_pow]
  congr 1
  ring

abbrev SplitSamples (k : ℕ) (p : GinibreFrameBulkParameters δ) :=
  FrozenSamples k p × ShearSamples k p

def ginibreFrameSplitLaw (k : ℕ) (p : GinibreFrameBulkParameters δ) : Measure (SplitSamples k p) :=
  (p.frozenLaw k).prod (p.shearLaw k)

instance (k : ℕ) (p : GinibreFrameBulkParameters δ) : IsProbabilityMeasure (ginibreFrameSplitLaw k p) := by
  unfold ginibreFrameSplitLaw
  infer_instance

def ginibreFrameSplitScaledRowShift (j : Fin k) (p : GinibreFrameBulkParameters δ) (z : SplitSamples k p) : ℝ :=
  p.width*‖ginibreFrameRowMeanShift (ginibreTangentFrozenClosingWeight z.1)
    (ginibreTangentConjugateShearRow z.2) j‖

theorem measurable_ginibreFrameSplitScaledRowShift (j : Fin k) (p : GinibreFrameBulkParameters δ) :
    Measurable (ginibreFrameSplitScaledRowShift j p) := by
  let I := Fin (p.sitesMinusOne+1)
  let E := ginibreTangentFrozenClosingWeight (k:=k) (n:=p.sitesMinusOne)
  let F (w : (I → Matrix (Fin k) (Fin k) ℂ) × ShearSamples k p) :=
    ginibreFrameRowMeanShift w.1 (ginibreTangentConjugateShearRow w.2) j
  let r (z : SplitSamples k p) : (I → Matrix (Fin k) (Fin k) ℂ) × ShearSamples k p := (E z.1,z.2)
  have hE : Measurable E := measurable_ginibreTangentFrozenClosingWeight
  have hr : Measurable r := (hE.comp measurable_fst).prodMk measurable_snd
  have hF : Measurable F := measurable_ginibreFrameFrozenShift_apply j
  exact ((hF.comp hr).norm).const_mul _

set_option maxHeartbeats 5200000 in
theorem uniformPowerIntegralBounds_ginibreFrameSplitScaledRowShift
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (j : Fin k)
    (h : UniformPowerIntegralBounds (tangentLaw k) (ginibreFrameNormalizedPrefixDeviation (δ:=δ) (k:=k))) :
    UniformPowerIntegralBounds (ginibreFrameSplitLaw k) (ginibreFrameSplitScaledRowShift (δ:=δ) j) := by
  have hA := uniformPowerIntegralBounds_ginibreFrameFrozenCenteredWeightBound hδ hδ' k h
  have hB := uniformPowerIntegralBounds_ginibreFrameFrozenInverseMeanBound hδ hδ' k h
  have hAB := hA.mul hB
  apply UniformPowerIntegralBounds.of_even (measurable_ginibreFrameSplitScaledRowShift j)
  intro m
  obtain ⟨D,hD,hRow⟩ := exists_ginibreFrameFrozenRowShift_evenMoments hδ hδ' k m
  obtain ⟨C,hC,hMom⟩ := hAB.bound ((m+1)*2)
  refine ⟨ENNReal.ofReal D*C,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,?_⟩
  intro p
  let r := (m+1)*2
  let A := ginibreFrameFrozenCenteredWeightBound (k:=k) p
  let B := ginibreFrameFrozenInverseMeanBound (k:=k) p
  let G (z : SplitSamples k p) := ENNReal.ofReal (|ginibreFrameSplitScaledRowShift j p z|^r)
  have hPoint (f : FrozenSamples k p) :
      (∫⁻ z, G (f,z) ∂p.shearLaw k)≤ENNReal.ofReal D*ENNReal.ofReal (|A f*B f|^r) := by
    let E := ginibreTangentFrozenClosingWeight f
    let X (x : ShearSamples k p) := ‖ginibreFrameRowMeanShift E (ginibreTangentConjugateShearRow x) j‖
    have hA₀ : 0<A f := ginibreFrameFrozenCenteredWeightBound_pos p f
    have hB₀ : 0<B f := ginibreFrameFrozenInverseMeanBound_pos p f
    have hC₀ := hRow p.mark_nonneg p.mark_bulk p.width_pos p.sitesMinusOne E
      (isUnit_det_sum_ginibreTangentFrozenClosingWeight f) j
      (mul_pos p.scale_pos hA₀) hB₀
      (norm_ginibreTangentFrozenClosingWeight_sub_one_le p f)
      (norm_ginibreTangentFrozenInverseMean_le p f)
    have hI : Integrable (fun x ↦ (X x)^r) (p.shearLaw k) := hC₀.1
    have hBound : (∫ x, (X x)^r ∂p.shearLaw k)≤
        D*(p.scale*A f*B f*p.scale/(p.sitesMinusOne+1:ℝ))^r := hC₀.2
    have hEq (x : ShearSamples k p) : G (f,x)=ENNReal.ofReal ((p.width*X x)^r) := by
      unfold G ginibreFrameSplitScaledRowShift
      rw [abs_of_nonneg (mul_nonneg p.width_pos.le (norm_nonneg _))]
    simp_rw [hEq]
    refine (lintegral_ofReal_mul_pow_le (fun _ ↦ norm_nonneg _) r hI hD.le p.width_pos.le hBound).trans_eq ?_
    have hS : p.width*(p.scale*A f*B f*p.scale/(p.sitesMinusOne+1:ℝ)) = A f*B f := by
      have he : p.width*(p.scale*A f*B f*p.scale/(p.sitesMinusOne+1:ℝ)) =
          (A f*B f)*(p.scale^2*p.width/(p.sitesMinusOne+1:ℝ)) := by ring
      rw [he,p.scale_sq]
      field_simp [ne_of_gt p.width_pos,show (p.sitesMinusOne+1:ℝ)≠0 by positivity]
    rw [hS,abs_of_nonneg (mul_nonneg hA₀.le hB₀.le)]
  change (∫⁻ z, G z ∂(p.frozenLaw k).prod (p.shearLaw k))≤_
  refine (lintegral_prod_le G).trans ((lintegral_mono hPoint).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (hMom p) _

theorem uniformPowerIntegralBounds_ginibreFrameScaledRowShift
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (j : Fin k)
    (h : UniformPowerIntegralBounds (tangentLaw k) (ginibreFrameNormalizedPrefixDeviation (δ:=δ) (k:=k))) :
    UniformPowerIntegralBounds (tangentLaw (k+1))
      (fun (p : GinibreFrameBulkParameters δ) x ↦ p.width*‖ginibreFrameTangentRowShift x j‖) := by
  exact (uniformPowerIntegralBounds_ginibreFrameSplitScaledRowShift hδ hδ' k j h).comp
    (fun p ↦ ginibreTangentRowSplit k p.sitesMinusOne) (fun p ↦ p.measurePreserving_rowSplit k)

end NHBandPoisson
