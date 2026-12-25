module

public import NHBandPoisson.AlignedMinorExpansion
public import NHBandPoisson.PrefactorComparisonReduction

/-! Express the actual profile prefactor as the amplitude-minor expansion. -/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The ungrouped minor expansion indexed by actual transverse shifts and
actual amplitude row selections. -/
noncomputable def alignedMinorExpansion (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ) : ℂ :=
  ∑ s ∈ transverseDiagonalSubsets a, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s.card *
    ∑ rows : Finset {i : Site W ℓ // i ∉ s},
      if h : rows.card = (survivingAmplitudeColumns a s).card then
        assignedMinorProduct (fun r ↦ maskMoment (survivingAmplitudeColumns a s)
          (spreadAlignedMoments b a z μ s r)) (transverseMinorMoments a s)
          rows (survivingAmplitudeColumns a s) h else 0

theorem determinantMoment_eq_alignedMinorExpansion (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1) :
    determinantMoment (alignedScaledRowMoments b a z μ) = alignedMinorExpansion b a z μ := by
  rw [determinantMoment_aligned_transverseDiagonal_expansion b a z μ hb]
  unfold alignedMinorExpansion
  apply Finset.sum_congr rfl
  intro s hs
  rw [determinantMoment_spreadAlignedMoments b a z μ hμ hb s hs,
    determinantMoment_spreadAligned_split_columns b a z μ hμ hb s]

/-- The conditional Jacobian prefactor is the finite amplitude-minor
expansion divided by the product of the pinned masses. -/
theorem expectedInvariantJacobian_eq_alignedMinorExpansion (b : Fin ℓ) (a : Fin W)
    (z : ℂ) (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (hb : μ b = 1) :
    expectedInvariantJacobian z (alignedVector a μ) =
      ENNReal.ofReal ((alignedMinorExpansion b a z μ).re / ∏ k, μ k) := by
  rw [expectedInvariantJacobian_eq_aligned_rowMoments b a z μ hμ hb,
    ← determinantMoment_eq_alignedMinorExpansion b a z μ hμ hb,
    determinantMoment_alignedScaledRowMoments b a z μ (fun k ↦ (hμ k).le),
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm,
    mul_div_cancel_right₀ _ (Finset.prod_pos (fun k _ ↦ hμ k)).ne']

theorem pinnedProfileMass_pos {k : ℕ} (x : Fin k → ℝ) (j : Fin (k + 1)) :
    0 < pinnedProfileMass x j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact zero_lt_one
  · exact Real.exp_pos _

/-- The mass-dependent factor in the actual marked intensity has the
amplitude-minor expansion at every pinned log-mass profile. -/
theorem profileJacobian_eq_alignedMinorExpansion (n k : ℕ) (z : ℂ) (x : Fin k → ℝ) :
    profileJacobian n k (z, x) =
      ENNReal.ofReal ((alignedMinorExpansion (0 : Fin (k + 1)) (0 : Fin (n + 2))
          z (pinnedProfileMass x)).re / ∏ b, pinnedProfileMass x b) :=
  expectedInvariantJacobian_eq_alignedMinorExpansion _ _ _ _
    (pinnedProfileMass_pos x) rfl

end NHBandPoisson
