module

public import NHBandPoisson.AlignedJacobian
public import NHBandPoisson.JacobianMoments
public import NHBandPoisson.DeterminantReductions

/-! Row moments of the Gaussian tangent matrix at a block-aligned eigenvector. -/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The center of a pinned chart at an aligned vector and prescribed eigenvalue. -/
noncomputable def alignedPinnedParameter (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ) :
    BandVector W ℓ :=
  Function.update (alignedVector a μ) (b, a) z

theorem alignedPinnedParameter_at_pin (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ) :
    alignedPinnedParameter b a z μ (b, a) = z := Function.update_self _ _ _

theorem pinnedVector_alignedPinnedParameter (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hb : μ b = 1) :
    pinnedVector (b, a) (alignedPinnedParameter b a z μ) = alignedVector a μ := by
  funext j
  by_cases h : j = (b, a)
  · subst j
    simp [alignedVector, hb]
  · simp [pinnedVector, alignedPinnedParameter, h]

theorem rowCoefficients_norm_sq_pos_aligned (a : Fin W) (μ : Fin ℓ → ℝ)
    (hμ : ∀ b, 0 < μ b) (r : Site W ℓ) :
    0 < ∑ j, ‖rowCoefficients (alignedVector a μ) r j‖ ^ 2 := by
  let c : RowSupport r := ⟨(r.1, a), Or.inl rfl⟩
  have hc : rowCoefficients (alignedVector a μ) r c = (Real.sqrt (μ r.1) : ℂ) := by
    simp [c, rowCoefficients, alignedVector]
  have hpos : 0 < ‖rowCoefficients (alignedVector a μ) r c‖ ^ 2 := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hμ r.1).le]
    exact hμ r.1
  exact hpos.trans_le (Finset.single_le_sum
    (f := fun j : RowSupport r ↦ ‖rowCoefficients (alignedVector a μ) r j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c))

/-- The expected invariant Jacobian at the aligned chart center is the mixed
determinant of the row moments, including when transverse coordinates vanish. -/
theorem expectedInvariantJacobian_eq_aligned_rowMoments (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1) :
    expectedInvariantJacobian z (alignedVector a μ) =
      ENNReal.ofReal (determinantMoment
        (jacobianRowSecondMoment (b, a) (alignedPinnedParameter b a z μ))).re := by
  let i : Site W ℓ := (b, a)
  let x := alignedPinnedParameter b a z μ
  have hv : pinnedVector i x = alignedVector a μ := pinnedVector_alignedPinnedParameter b a z μ hb
  have hx : x i = z := alignedPinnedParameter_at_pin b a z μ
  have hnorm (r : Site W ℓ) : 0 < ∑ j, ‖rowCoefficients (pinnedVector i x) r j‖ ^ 2 := by
    rw [hv]
    exact rowCoefficients_norm_sq_pos_aligned a μ hμ r
  have h := expectedPinnedSquaredJacobian_eq_invariant_of_row_norm_pos i x hnorm
  rw [hv, hx, expectedPinnedSquaredJacobian_eq_determinantMoment] at h
  exact h.symm

/-- The centered part of a row moment is the supported covariance projection,
with zero centered entries in the spectral column. -/
theorem jacobianRowSecondMoment_apply_projection (i : Site W ℓ) (x : BandVector W ℓ)
    (r c d : Site W ℓ) (hr : 0 < ∑ j, ‖rowCoefficients (pinnedVector i x) r j‖ ^ 2) :
    jacobianRowSecondMoment i x r c d =
      (if c ≠ i ∧ d ≠ i ∧ Adjacent r.1 c.1 ∧ Adjacent r.1 d.1 then
        (2 * ((((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : ℂ)) *
          ((if c = d then 1 else 0) -
            conj (pinnedVector i x c) * pinnedVector i x d /
              ((∑ j, ‖rowCoefficients (pinnedVector i x) r j‖ ^ 2 : ℝ) : ℂ))
      else 0) + jacobianRowMean i x r c * conj (jacobianRowMean i x r d) := by
  by_cases hc : c = i <;> by_cases hd : d = i <;>
    by_cases hrc : Adjacent r.1 c.1 <;> by_cases hrd : Adjacent r.1 d.1 <;>
    simp [jacobianRowSecondMoment, jacobianRowCoefficients, hc, hd, hrc, hrd]
  rw [sum_gaussianResidualCoefficients_mul_conj _ hr]
  left
  simp only [rowCoefficients, Subtype.mk.injEq, Complex.ofReal_sum, Complex.ofReal_pow]

private theorem alignedVector_apply_of_transverse (a : Fin W) (μ : Fin ℓ → ℝ)
    {j : Site W ℓ} (h : j.2 ≠ a) : alignedVector a μ j = 0 := by
  simp [alignedVector, h]

/-- A transverse column has only the deterministic diagonal shift. -/
theorem jacobianRowMean_aligned_transverse (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (hb : μ b = 1) (r c : Site W ℓ) (hc : c.2 ≠ a) :
    jacobianRowMean (b, a) (alignedPinnedParameter b a z μ) r c =
      if r = c then -z else 0 := by
  have hci : c ≠ (b, a) := fun h ↦ hc (congrArg Prod.snd h)
  unfold jacobianRowMean
  rw [ite_eq_right hci, pinnedVector_alignedPinnedParameter b a z μ hb, alignedPinnedParameter_at_pin]
  by_cases hrc : Adjacent r.1 c.1 <;> by_cases he : r = c <;>
    simp [hrc, he, gaussianRowLift, rowCoefficients, alignedVector_apply_of_transverse a μ hc]

/-- The amplitude part of a transverse row is centered. -/
theorem jacobianRowMean_aligned_amplitude_of_transverse_row
    (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ) (hb : μ b = 1)
    (r c : Site W ℓ) (hr : r.2 ≠ a) (hc : c.2 = a) :
    jacobianRowMean (b, a) (alignedPinnedParameter b a z μ) r c = 0 := by
  have hrc : r ≠ c := fun h ↦ hr ((congrArg Prod.snd h).trans hc)
  unfold jacobianRowMean
  rw [pinnedVector_alignedPinnedParameter b a z μ hb, alignedVector_apply_of_transverse a μ hr]
  by_cases hi : c = (b, a) <;> by_cases ha : Adjacent r.1 c.1 <;>
    simp [hi, ha, gaussianRowLift, hrc]

/-- At an aligned vector the amplitude and transverse coordinates have zero
cross moment in every row, including the deterministic means. -/
theorem jacobianRowSecondMoment_aligned_cross_eq_zero (b : Fin ℓ) (a : Fin W)
    (z : ℂ) (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1)
    (r c d : Site W ℓ) (hc : c.2 = a) (hd : d.2 ≠ a) :
    jacobianRowSecondMoment (b, a) (alignedPinnedParameter b a z μ) r c d = 0 := by
  have hcd : c ≠ d := fun h ↦ hd ((congrArg Prod.snd h).symm.trans hc)
  have hnorm : 0 < ∑ j, ‖rowCoefficients
      (pinnedVector (b, a) (alignedPinnedParameter b a z μ)) r j‖ ^ 2 := by
    rw [pinnedVector_alignedPinnedParameter b a z μ hb]
    exact rowCoefficients_norm_sq_pos_aligned a μ hμ r
  rw [jacobianRowSecondMoment_apply_projection _ _ _ _ _ hnorm]
  have hcov : (if c ≠ (b, a) ∧ d ≠ (b, a) ∧ Adjacent r.1 c.1 ∧ Adjacent r.1 d.1 then
        (2 * ((((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : ℂ)) *
          ((if c = d then 1 else 0) -
            conj (pinnedVector (b, a) (alignedPinnedParameter b a z μ) c) *
              pinnedVector (b, a) (alignedPinnedParameter b a z μ) d /
              ((∑ j, ‖rowCoefficients (pinnedVector (b, a) (alignedPinnedParameter b a z μ)) r j‖ ^ 2 : ℝ) : ℂ))
      else 0) = 0 := by
    rw [pinnedVector_alignedPinnedParameter b a z μ hb, alignedVector_apply_of_transverse a μ hd]
    split
    · simp
    · rfl
  rw [hcov, zero_add]
  by_cases hr : r.2 = a
  · have hrd : r ≠ d := fun h ↦ hd ((congrArg Prod.snd h).symm.trans hr)
    rw [jacobianRowMean_aligned_transverse b a z μ hb r d hd, ite_eq_right hrd, map_zero, mul_zero]
  · rw [jacobianRowMean_aligned_amplitude_of_transverse_row b a z μ hb r c hr hc, zero_mul]

end NHBandPoisson
