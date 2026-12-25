module

public import NHBandPoisson.AlignedMomentScaling
public import NHBandPoisson.DeterminantPositivity

/-! Separate centered moments from the deterministic means at the aligned chart center. -/

@[expose] public section

open scoped BigOperators NNReal ENNReal ComplexConjugate ComplexOrder Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The second moment of one independent supported matrix entry. -/
noncomputable def entryVariance (W : ℕ) : ℝ := 2 * (((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)

theorem entryVariance_nonneg (W : ℕ) : 0 ≤ entryVariance W := by unfold entryVariance; positivity

/-- The centered scaled Jacobian row, expressed as a Gram matrix. -/
noncomputable def centeredAlignedRowMoment (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (r : Site W ℓ) : BandMatrix W ℓ :=
  let C : Matrix (Site W ℓ) (RowSupport r) ℂ := Matrix.of fun c j ↦
    alignedColumnFactors a μ c * jacobianRowCoefficients (b, a) (alignedPinnedParameter b a z μ) r c j
  entryVariance W • (C * Cᴴ)

/-- The scaled mean of a row. -/
noncomputable def scaledAlignedMean (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (r : Site W ℓ) : BandVector W ℓ :=
  fun c ↦ alignedColumnFactors a μ c * jacobianRowMean (b, a) (alignedPinnedParameter b a z μ) r c

theorem centeredAlignedRowMoment_posSemidef (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (r : Site W ℓ) :
    (centeredAlignedRowMoment b a z μ r).PosSemidef := by
  dsimp only [centeredAlignedRowMoment]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (entryVariance_nonneg W)

/-- The scaled row moment is the centered covariance plus the rank-one mean. -/
theorem alignedScaledRowMoments_eq_centered_add_mean (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (r : Site W ℓ) :
    alignedScaledRowMoments b a z μ r =
      centeredAlignedRowMoment b a z μ r +
        Matrix.vecMulVec (scaledAlignedMean b a z μ r) (fun j ↦ conj (scaledAlignedMean b a z μ r j)) := by
  ext c d
  simp only [alignedScaledRowMoments, scaleMomentColumns, Matrix.of_apply, jacobianRowSecondMoment,
    centeredAlignedRowMoment, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, scaledAlignedMean, Complex.real_smul,
    Complex.star_def, map_mul]
  simp_rw [show ∀ j : RowSupport r,
    (alignedColumnFactors a μ c * jacobianRowCoefficients (b, a) (alignedPinnedParameter b a z μ) r c j) *
      (conj (alignedColumnFactors a μ d) *
        conj (jacobianRowCoefficients (b, a) (alignedPinnedParameter b a z μ) r d j)) =
    (alignedColumnFactors a μ c * conj (alignedColumnFactors a μ d)) *
      (jacobianRowCoefficients (b, a) (alignedPinnedParameter b a z μ) r c j *
        conj (jacobianRowCoefficients (b, a) (alignedPinnedParameter b a z μ) r d j)) by
      intro j
      ring, ← Finset.mul_sum]
  unfold entryVariance
  push_cast
  ring

theorem alignedRowMass_eq_supportedMass (a : Fin W) (μ : Fin ℓ → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) (r : Site W ℓ) :
    alignedRowMass a μ r = ∑ k, if Adjacent r.1 k then μ k else 0 := by
  unfold alignedRowMass
  rw [← directionLengthSq_keepBlocks_eq_rowCoefficients]
  unfold directionLengthSq
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : Adjacent r.1 b
  · simp only [keepBlocks, hb, ite_true]
    exact blockMass_alignedVector a μ b (hμ b)
  · simp [keepBlocks, hb]

/-- The centered covariance entries depend on the row's block and the column
locations. The spectral column has no centered contribution. -/
theorem centeredAlignedRowMoment_projection (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1) (r c d : Site W ℓ) :
    centeredAlignedRowMoment b a z μ r c d =
      alignedColumnFactors a μ c * conj (alignedColumnFactors a μ d) *
        (if c ≠ (b, a) ∧ d ≠ (b, a) ∧ Adjacent r.1 c.1 ∧ Adjacent r.1 d.1 then
          (entryVariance W : ℂ) * ((if c = d then 1 else 0) -
            conj (alignedVector a μ c) * alignedVector a μ d / (alignedRowMass a μ r : ℂ))
        else 0) := by
  let x := alignedPinnedParameter b a z μ
  have hr : 0 < ∑ j, ‖rowCoefficients (pinnedVector (b, a) x) r j‖ ^ 2 := by
    rw [pinnedVector_alignedPinnedParameter b a z μ hb]
    exact rowCoefficients_norm_sq_pos_aligned a μ hμ r
  have hproj := jacobianRowSecondMoment_apply_projection (b, a) x r c d hr
  rw [pinnedVector_alignedPinnedParameter b a z μ hb] at hproj
  have he := congrFun (congrFun (alignedScaledRowMoments_eq_centered_add_mean b a z μ r) c) d
  change alignedColumnFactors a μ c * conj (alignedColumnFactors a μ d) *
    jacobianRowSecondMoment (b, a) x r c d =
    centeredAlignedRowMoment b a z μ r c d +
      scaledAlignedMean b a z μ r c * conj (scaledAlignedMean b a z μ r d) at he
  rw [hproj] at he
  have hm : scaledAlignedMean b a z μ r c * conj (scaledAlignedMean b a z μ r d) =
      alignedColumnFactors a μ c * conj (alignedColumnFactors a μ d) *
        (jacobianRowMean (b, a) x r c * conj (jacobianRowMean (b, a) x r d)) := by
    simp only [scaledAlignedMean, map_mul, x]
    ring
  rw [mul_add, hm] at he
  have hc : ((entryVariance W : ℝ) : ℂ) =
      2 * ((((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : ℂ) := by
    simp only [entryVariance, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hc]
  exact (add_right_cancel he).symm

theorem centeredAlignedRowMoment_eq_of_block_eq (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1)
    {r s : Site W ℓ} (hrs : r.1 = s.1) :
    centeredAlignedRowMoment b a z μ r = centeredAlignedRowMoment b a z μ s := by
  ext c d
  rw [centeredAlignedRowMoment_projection b a z μ hμ hb,
    centeredAlignedRowMoment_projection b a z μ hμ hb,
    alignedRowMass_eq_supportedMass a μ (fun k ↦ (hμ k).le) r,
    alignedRowMass_eq_supportedMass a μ (fun k ↦ (hμ k).le) s, hrs]

/-- Two transverse entries have diagonal covariance, independent of the masses. -/
theorem centeredAlignedRowMoment_transverse (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1)
    (r c d : Site W ℓ) (hc : c.2 ≠ a) (hd : d.2 ≠ a) :
    centeredAlignedRowMoment b a z μ r c d =
      if c = d ∧ Adjacent r.1 c.1 then (entryVariance W : ℂ) else 0 := by
  have hci : c ≠ (b, a) := fun h ↦ hc (congrArg Prod.snd h)
  have hdi : d ≠ (b, a) := fun h ↦ hd (congrArg Prod.snd h)
  rw [centeredAlignedRowMoment_projection b a z μ hμ hb]
  by_cases h : c = d
  · subst d
    simp [hci, hc, alignedColumnFactors, alignedVector]
  · simp [h, hci, hdi, hc, hd, alignedColumnFactors, alignedVector]

end NHBandPoisson
