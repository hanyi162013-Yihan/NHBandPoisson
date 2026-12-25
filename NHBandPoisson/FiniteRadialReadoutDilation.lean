module

public import NHBandPoisson.MeasurableFiniteRanks
public import Mathlib.Analysis.Complex.Basic

/-! A nonzero dilation preserves radial ranks, including the fixed
tie-breaking order. -/

@[expose] public section

noncomputable section

open Function

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [LinearOrder I]

theorem finiteTieRank_norm_mul_nonzero (x : I → ℂ) {c : ℂ} (hc : c ≠ 0) :
    finiteTieRank (fun j ↦ ‖c * x j‖) = finiteTieRank (fun j ↦ ‖x j‖) := by
  funext i
  have hC : 0 < ‖c‖ := norm_pos_iff.mpr hc
  simp only [finiteTieRank, finiteStrictRank, Fintype.card_subtype, Finset.card_filter,
    Prod.Lex.toLex_lt_toLex, norm_mul, mul_lt_mul_iff_of_pos_left hC, mul_right_inj' hC.ne']

theorem finiteRankedLabel_norm_mul_nonzero (x : I → ℂ) {c : ℂ} (hc : c ≠ 0) (q : ℕ) :
    finiteRankedLabel (fun j ↦ ‖c * x j‖) q = finiteRankedLabel (fun j ↦ ‖x j‖) q := by
  unfold finiteRankedLabel
  rw [finiteTieRank_norm_mul_nonzero x hc]

theorem finiteRankedReadout_norm_mul_nonzero (x : I → ℂ) {c : ℂ} (hc : c ≠ 0) (q : ℕ) :
    finiteRankedReadout (fun j ↦ ‖c * x j‖) (fun j ↦ c * x j) 0 q =
      c * finiteRankedReadout (fun j ↦ ‖x j‖) x 0 q := by
  simp only [finiteRankedReadout, finiteRankedLabel_norm_mul_nonzero x hc]
  cases finiteRankedLabel (fun j ↦ ‖x j‖) q <;> simp

end NHBandPoisson
