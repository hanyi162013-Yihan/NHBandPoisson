module

public import NHBandPoisson.GinibreBridgeConvolution

/-! A symmetric convolution semigroup peaks at the identity because
the two half-time densities have the same squared integral. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem ginibreKernelConvolutionSemigroup_peak_at_identity
    (μ : Measure G) [IsInvInvariant μ] [IsMulRightInvariant μ]
    (p : ℝ → G → ℝ≥0∞) (hSG : ginibreKernelConvolutionSemigroup μ p)
    {t : ℝ} (ht : 0 < t) (hMeas : Measurable (p (t/2)))
    (hEven : ∀ x : G, p (t/2) x⁻¹=p (t/2) x)
    (hFin : ∀ x : G, p (t/2) x≠∞) (z : G) :
    p t z ≤ p t 1 := by
  let q := p (t/2)
  let r (x : G) := x⁻¹*z
  have hS (u : G) : (∫⁻ x, q x*q (x⁻¹*u) ∂μ)=p t u := by
    simpa only [add_halves] using hSG (t/2) (t/2) (by positivity) (by positivity) u
  have hAt : (∫⁻ x, q x*q x ∂μ)=p t 1 := by
    simpa only [q,mul_one,hEven] using hS 1
  have hR : MeasurePreserving r μ μ :=
    (measurePreserving_mul_right μ z).comp (measurePreserving_inv μ)
  have hMeasSq : Measurable (fun x : G ↦ q x*q x) := hMeas.mul hMeas
  have hSq : (∫⁻ x, q (r x)*q (r x) ∂μ)=p t 1 := by
    rw [← lintegral_map hMeasSq hR.measurable,hR.map_eq,hAt]
  have hPoint (x : G) : 2*(q x*q (r x)) ≤ q x*q x+q (r x)*q (r x) := by
    have h₁ : q x ≠ ∞ := hFin x
    have h₂ : q (r x) ≠ ∞ := hFin (r x)
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_mul,ENNReal.toReal_add (ENNReal.mul_ne_top h₁ h₁)
      (ENNReal.mul_ne_top h₂ h₂),ENNReal.toReal_ofNat]
    nlinarith only [sq_nonneg ((q x).toReal-(q (r x)).toReal)]
  have hProd : Measurable (fun x ↦ q x*q (r x)) := hMeas.mul (hMeas.comp hR.measurable)
  have hDoubled : 2*p t z ≤ 2*p t 1 := by
    calc
      _ = ∫⁻ x, 2*(q x*q (r x)) ∂μ := by
        rw [lintegral_const_mul _ hProd,hS z]
      _ ≤ ∫⁻ x, q x*q x+q (r x)*q (r x) ∂μ := lintegral_mono hPoint
      _ = _ := by rw [lintegral_add_left hMeasSq,hAt,hSq,two_mul]
  have h := mul_le_mul_of_nonneg_left hDoubled (show 0 ≤ (2:ℝ≥0∞)⁻¹ by positivity)
  rwa [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by finiteness),one_mul,one_mul] at h

end NHBandPoisson
