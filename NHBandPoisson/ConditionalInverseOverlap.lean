module

public import NHBandPoisson.InverseOverlapRegressionBound

/-! Normalize the inverse-overlap numerator under the fixed right-line
Kac–Rice weight. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def inverseOverlapByAdjugate (S : BandMatrix W ℓ) : ℝ :=
  inverseOverlapAdjugateNumerator S/‖S.charpoly.coeff 1‖^2

theorem measurable_inverseOverlapByAdjugate :
    Measurable (inverseOverlapByAdjugate (W := W) (ℓ := ℓ)) :=
  continuous_inverseOverlapAdjugateNumerator.measurable.div
    (((continuous_charpoly_coeff 1).norm).pow 2).measurable

theorem charpolyCoeff_mul_inverseOverlapByAdjugate_le (S : BandMatrix W ℓ) :
    ‖S.charpoly.coeff 1‖^2*inverseOverlapByAdjugate S ≤ inverseOverlapAdjugateNumerator S := by
  unfold inverseOverlapByAdjugate
  by_cases h : ‖S.charpoly.coeff 1‖^2=0
  · rw [h,zero_mul]
    exact inverseOverlapAdjugateNumerator_nonneg S
  · rw [← mul_div_assoc,mul_comm (‖S.charpoly.coeff 1‖^2),mul_div_cancel_right₀ _ h]

noncomputable def conditionalInverseOverlapMean (z : ℂ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  (∫⁻ A, let S := matrixRegression v (z • v) A-z • 1
    ENNReal.ofReal (‖S.charpoly.coeff 1‖^2*inverseOverlapByAdjugate S) ∂matrixLaw W ℓ)/
    expectedInvariantJacobian z v

theorem conditionalInverseOverlapMean_le_four (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) (hz : ‖z‖≤1)
    (v : BandVector W ℓ) (hv : ∀ b, 0<blockMass v b) :
    conditionalInverseOverlapMean z v≤4 := by
  let D := expectedInvariantJacobian z v
  let G (A : BandMatrix W ℓ) := matrixRegression v (z • v) A-z • 1
  let F := ∫⁻ A, ENNReal.ofReal (‖(G A).charpoly.coeff 1‖^2*inverseOverlapByAdjugate (G A)) ∂matrixLaw W ℓ
  have hF : F≤expectedInverseOverlapAdjugateNumerator z v := by
    apply lintegral_mono
    exact fun A ↦ ENNReal.ofReal_le_ofReal (charpolyCoeff_mul_inverseOverlapByAdjugate_le (G A))
  have h := hF.trans (expectedInverseOverlapAdjugateNumerator_le hW hℓ z hz v hv)
  change F≤4*D at h
  change F/D≤4
  by_cases h₀ : D=0
  · have hF₀ : F=0 := le_zero_iff.mp (by simpa only [h₀,mul_zero] using h)
    simp [hF₀]
  by_cases hTop : D=⊤
  · simp [hTop]
  exact (ENNReal.div_le_iff_le_mul (Or.inl h₀) (Or.inl hTop)).mpr h

end NHBandPoisson
