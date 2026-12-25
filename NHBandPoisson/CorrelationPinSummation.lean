module

public import NHBandPoisson.PinnedCorrelationRow

/-! Summing over row pins preserves exponential decay by the triangle
inequality, and integration over a spectral set gives its area factor. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem sum_correlationPinDecay_le {B t : ℝ} (ht : 0≤t)
    (d : Fin ℓ → Fin ℓ → ℕ) (hSymm : ∀ a b,d a b=d b a)
    (hTri : ∀ a b c,d a c≤d a b+d b c) (x y : Site W ℓ)
    (hSum : (∑ a : Site W ℓ,Real.exp (-(t/2)*(d x.1 a.1:ℝ)))≤B) :
    (∑ a : Site W ℓ, Real.exp (-t*((d a.1 x.1:ℝ)+(d a.1 y.1:ℝ))))≤
      B*Real.exp (-(t/2)*(d x.1 y.1:ℝ)) := by
  have hPoint (a : Site W ℓ) : Real.exp (-t*((d a.1 x.1:ℝ)+(d a.1 y.1:ℝ)))≤
      Real.exp (-(t/2)*(d x.1 y.1:ℝ))*Real.exp (-(t/2)*(d x.1 a.1:ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hSymm a.1 x.1]
    have hD : (d x.1 y.1:ℝ)≤(d x.1 a.1:ℝ)+(d a.1 y.1:ℝ) := by
      exact_mod_cast hTri x.1 a.1 y.1
    have hY : 0≤(d a.1 y.1:ℝ) := Nat.cast_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hD ht,mul_nonneg ht hY]
  calc
    _ ≤ ∑ a : Site W ℓ, Real.exp (-(t/2)*(d x.1 y.1:ℝ))*Real.exp (-(t/2)*(d x.1 a.1:ℝ)) :=
      Finset.sum_le_sum fun a _ ↦ hPoint a
    _ = _ * (∑ a : Site W ℓ,Real.exp (-(t/2)*(d x.1 a.1:ℝ))) := (Finset.mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSum (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 1100000 in
theorem lintegral_boxMatrixMark_on_bulk_le_of_pins
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W) (hℓ : 0<ℓ) (hR : ∀ b,R b b)
    (μ : Measure (BandMatrix W ℓ))
    (hS : ∀ᵐ A ∂μ,A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ,∀ i,IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : let P : BoxEntrySupport W ℓ := fun q ↦ R q.1.1 q.2.1
      ∀ i,μ=((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i))
    {G : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hG : Measurable G)
    {δ t C B : ℝ} (ht : 0≤t) (hC₀ : 0≤C)
    (d : Fin ℓ → Fin ℓ → ℕ) (hSymm : ∀ a b,d a b=d b a)
    (hTri : ∀ a b c,d a c≤d a b+d b c) (x y : Site W ℓ)
    (hSum : (∑ a : Site W ℓ,Real.exp (-(t/2)*(d x.1 a.1:ℝ)))≤B)
    (hPins : ∀ᵐ z ∂(volume : Measure ℂ),z∈bulk δ →
      ∀ a : Site W ℓ,boxRowMarkedDensity (fun q : Site W ℓ × Site W ℓ ↦ R q.1.1 q.2.1) a
        (fun q ↦ boxSpectralInversePowerMark R 1 q*G q) z≤
        ENNReal.ofReal (C*Real.exp (-t*((d a.1 x.1:ℝ)+(d a.1 y.1:ℝ)))))
    {S : Set ℂ} (hMeas : MeasurableSet S) (hBulk : S⊆bulk δ) :
    (∫⁻ A,∑ j : Fin (Fintype.card (Site W ℓ)),
      G (orderedEigenvalues A j,A)*S.indicator (fun _ ↦ (1:ℝ≥0∞)) (orderedEigenvalues A j) ∂μ)≤
      ENNReal.ofReal (C*B*Real.exp (-(t/2)*(d x.1 y.1:ℝ)))*(volume : Measure ℂ) S := by
  let P : BoxEntrySupport W ℓ := fun q ↦ R q.1.1 q.2.1
  let H (q : ℂ × BandMatrix W ℓ) := boxSpectralInversePowerMark R 1 q*G q
  let F : ℂ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  let L := ENNReal.ofReal (C*B*Real.exp (-(t/2)*(d x.1 y.1:ℝ)))
  have hF : Measurable F := measurable_const.indicator hMeas
  rw [lintegral_boxUnweightedMatrixMark R hW hℓ hR μ hS hC hμ hG hF]
  change (∫⁻ z,(∑ a : Site W ℓ,boxRowMarkedDensity P a H z)*F z)≤L*(volume : Measure ℂ) S
  calc
    _ ≤ ∫⁻ z,L*F z := by
      apply lintegral_mono_ae
      filter_upwards [hPins] with z hz
      by_cases h : z∈S
      · have h₁ := Finset.sum_le_sum (s := (Finset.univ : Finset (Site W ℓ)))
          (fun a _ ↦ hz (hBulk h) a)
        have h₂ :
            (∑ a : Site W ℓ,ENNReal.ofReal (C*Real.exp (-t*((d a.1 x.1:ℝ)+(d a.1 y.1:ℝ)))))≤L := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),← Finset.mul_sum]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (sum_correlationPinDecay_le ht d hSymm hTri x y hSum) hC₀
        exact mul_le_mul' (h₁.trans h₂) le_rfl
      · simp [F,h]
    _ = _ := by
      rw [lintegral_const_mul _ hF]
      unfold F
      rw [lintegral_indicator hMeas,lintegral_const,Measure.restrict_apply_univ,one_mul]

end NHBandPoisson
