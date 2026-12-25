module

public import NHBandPoisson.BoxSecondInverseMarkBoundedWidths

/-! Turn a bound on the sum of the pinned weights into the bound on
the second inverse-mark spectral density. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_boxSecondInverseMark_le_of_sum_pinnedWeightMean
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) [IsFiniteMeasure μ]
    (hW : 0<W) (hℓ : 0<ℓ) (hR : ∀ b, R b b)
    (hS : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hCopr : ∀ᵐ A ∂μ, ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
      ∀ i, μ = ((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i))
    {δ C : ℝ} (hC : 0≤C)
    (h : ∀ᵐ z : ℂ ∂volume, z∈bulk δ → (∑ i, pinnedWeightMean R μ i 2 z)≤C*W*ℓ) :
    ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
      boxMarkedDensity (W := W) (fun p ↦ R p.1.1 p.2.1) (boxSpectralInversePowerMark R 2) z≤ENNReal.ofReal C := by
  let n := ((W*ℓ:ℕ):ℝ≥0∞)
  have hn : n≠0 := by simp [n,hW.ne',hℓ.ne']
  have hn' : n≠⊤ := ENNReal.natCast_ne_top _
  have hEq := eventually_all.mpr (fun (i : Site W ℓ) ↦
    ae_boxRowInverseWeightDensity_eq_pinnedWeightMean R μ hW hR i 2 hS hCopr (hμ i))
  filter_upwards [hEq,h] with z hz hZ
  intro hzδ
  change n⁻¹*(∑ i, boxRowInverseWeightDensity R i 2 z)≤_
  simp_rw [hz]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ pinnedWeightMean_nonneg _ _ _ _ _)]
  refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hZ hzδ)) zero_le).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hC (Nat.cast_nonneg W)),ENNReal.ofReal_mul hC,
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  rw [show n⁻¹*(ENNReal.ofReal C*↑W*↑ℓ)=n⁻¹*n*ENNReal.ofReal C by
    unfold n
    push_cast
    ring,ENNReal.inv_mul_cancel hn hn',one_mul]

end NHBandPoisson
