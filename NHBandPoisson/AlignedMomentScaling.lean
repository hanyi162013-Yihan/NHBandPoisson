module

public import NHBandPoisson.AlignedRowMoments
public import NHBandPoisson.LogMassIntensity

/-! Change from pinned coordinates to the amplitude coordinates in Appendix B. -/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Amplitude variations are measured relative to the aligned coordinate in
each block. The transverse column factor has already been extracted. -/
noncomputable def alignedColumnFactors (a : Fin W) (μ : Fin ℓ → ℝ)
    (c : Site W ℓ) : ℂ :=
  if c.2 = a then (Real.sqrt (μ c.1) : ℂ) else 1

theorem prod_alignedColumnFactors (a : Fin W) (μ : Fin ℓ → ℝ) :
    (∏ c, alignedColumnFactors a μ c) = ∏ b, (Real.sqrt (μ b) : ℂ) := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro b _
  simp [alignedColumnFactors, Finset.prod_ite_eq']

theorem norm_prod_alignedColumnFactors_sq (a : Fin W) (μ : Fin ℓ → ℝ)
    (hμ : ∀ b, 0 ≤ μ b) :
    ‖∏ c, alignedColumnFactors a μ c‖ ^ 2 = ∏ b, μ b := by
  rw [prod_alignedColumnFactors, norm_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro b _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hμ b)]

/-- Row moments after converting the amplitude columns to relative coordinates. -/
noncomputable def alignedScaledRowMoments (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ) :
    Site W ℓ → BandMatrix W ℓ :=
  scaleMomentColumns (alignedColumnFactors a μ)
    (jacobianRowSecondMoment (b, a) (alignedPinnedParameter b a z μ))

theorem determinantMoment_alignedScaledRowMoments (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 ≤ μ k) :
    determinantMoment (alignedScaledRowMoments b a z μ) =
      ((∏ k, μ k : ℝ) : ℂ) *
        determinantMoment (jacobianRowSecondMoment (b, a) (alignedPinnedParameter b a z μ)) := by
  rw [alignedScaledRowMoments, determinantMoment_scaleColumns, norm_prod_alignedColumnFactors_sq a μ hμ]

/-- The sum of the available variances before the common variance factor. -/
noncomputable def alignedRowMass (a : Fin W) (μ : Fin ℓ → ℝ) (r : Site W ℓ) : ℝ :=
  ∑ j, ‖rowCoefficients (alignedVector a μ) r j‖ ^ 2

/-- The share of a supported amplitude block in the row constraint. -/
noncomputable def alignedRowShare (a : Fin W) (μ : Fin ℓ → ℝ)
    (r : Site W ℓ) (k : Fin ℓ) : ℝ :=
  if Adjacent r.1 k then μ k / alignedRowMass a μ r else 0

private theorem alignedVector_apply_of_amplitude (a : Fin W) (μ : Fin ℓ → ℝ)
    {j : Site W ℓ} (h : j.2 = a) : alignedVector a μ j = (Real.sqrt (μ j.1) : ℂ) := by
  simp [alignedVector, h]

/-- The spectral column has deterministic row mean `-v_r`. -/
theorem scaledAlignedRowMean_at_pin (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hb : μ b = 1) (r : Site W ℓ) :
    alignedColumnFactors a μ (b, a) *
      jacobianRowMean (b, a) (alignedPinnedParameter b a z μ) r (b, a) =
      -alignedVector a μ r := by
  simp [alignedColumnFactors, hb, jacobianRowMean, pinnedVector_alignedPinnedParameter b a z μ hb]

/-- The distinguished amplitude mean is the neighborhood-share average
minus the diagonal shift. It vanishes for a transverse row. -/
theorem scaledAlignedRowMean_amplitude (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 ≤ μ k) (hb : μ b = 1)
    (r c : Site W ℓ) (hc : c.2 = a) (hpin : c ≠ (b, a)) :
    alignedColumnFactors a μ c *
      jacobianRowMean (b, a) (alignedPinnedParameter b a z μ) r c =
      alignedVector a μ r * z *
        ((alignedRowShare a μ r c.1 : ℂ) - if r = c then 1 else 0) := by
  rw [jacobianRowMean, ite_eq_right hpin, pinnedVector_alignedPinnedParameter b a z μ hb,
    alignedPinnedParameter_at_pin]
  have he : alignedColumnFactors a μ c = (Real.sqrt (μ c.1) : ℂ) := by
    simp [alignedColumnFactors, hc]
  have hvc := alignedVector_apply_of_amplitude a μ hc
  have hvc2 : ((Real.sqrt (μ c.1) : ℂ)) * ((Real.sqrt (μ c.1) : ℂ)) = (μ c.1 : ℂ) := by
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (hμ _)]
  have hshift : alignedColumnFactors a μ c * (if r = c then z else 0) =
      alignedVector a μ r * z * (if r = c then 1 else 0) := by
    by_cases h : r = c
    · subst r
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, he, hvc]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  rw [mul_sub, hshift, mul_sub]
  congr 1
  by_cases ha : Adjacent r.1 c.1
  · rw [dite_eq_left ha]
    simp only [gaussianRowLift, rowCoefficients, hvc, Complex.conj_ofReal, alignedRowShare, ite_eq_left ha,
      Complex.ofReal_div, he]
    have hm : (∑ j : RowSupport r, ‖alignedVector a μ j.val‖ ^ 2) = alignedRowMass a μ r := rfl
    rw [hm]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = ((Real.sqrt (μ c.1) : ℂ) * (Real.sqrt (μ c.1) : ℂ)) *
          ((alignedRowMass a μ r : ℂ)⁻¹ * z * alignedVector a μ r) := by ring
      _ = _ := by rw [hvc2]; ring
  · rw [dite_eq_right ha, alignedRowShare, ite_eq_right ha, Complex.ofReal_zero, mul_zero, mul_zero]

end NHBandPoisson
