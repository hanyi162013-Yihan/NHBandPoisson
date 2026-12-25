module

public import NHBandPoisson.RevisedCoreEndProbability
public import NHBandPoisson.RevisedCoreShiftWindow

/-! The strict tail of the endpoint evaluation norm is controlled
by strict tails of the two completed source windows. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}
local notation "μ" => (openMatrixLaw W n)

/-- Completion changes only diagonal entries, preserving support
of each source row on its three-block window. -/
theorem ae_poisson_column_completed_source_pos (hw : 0 < W) (i : Site W n) (w : ℂ) :
    ∀ᵐ X ∂μ, 0 < ‖revisedCoreInverseWindow i i.1 (revisedCoreCompletion w X)‖ := by
  filter_upwards [ae_revisedCoreCompletion_det hw w,ae_openMatrixLaw_supported W n] with X hd hs
  apply revisedCore_source_window_pos _ i hd
  intro j hj
  have hij : i ≠ j := fun he ↦ hj (Or.inl (congrArg Prod.fst he))
  simp [revisedCoreCompletion,hij,hs i j hj]

theorem poisson_column_end_tail (hw : 0 < W) (hn : 2 ≤ n) (k : Fin n) (w : ℂ)
    (b : Fin 2) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal ((W:ℝ)/1024) * μ {X | s < revisedCoreHS W (revisedCoreEndMap hn k w b X)} ≤
      ∑ i : Site W 2, μ {X | s < 1048576 *
        revisedCoreWindowQuot (revisedCoreEnds W hn i) k (revisedCoreCompletion w X)} := by
  refine le_trans ?_ ((revisedCore_end_probability hw hn k w b hs).trans ?_)
  · refine mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le
    intro X hX
    change s < revisedCoreHS W (revisedCoreEndMap hn k w b X) at hX
    exact hX.le
  refine Finset.sum_le_sum fun i _ ↦ measure_mono_ae ?_
  let j := revisedCoreEnds W hn i
  filter_upwards [ae_poisson_column_completed_source_pos hw j w] with X hp hX
  let T := revisedCoreCompletion w X
  have hd : (s / 1048576 * ‖revisedCoreInverseWindow j j.1 T‖)^2 <
      ‖revisedCoreInverseWindow j k T‖^2 := by
    rw [mul_pow]
    exact hX.2
  change s < 1048576 * revisedCoreWindowQuot j k T
  rw [revisedCoreWindowQuot,← div_lt_iff₀' (by norm_num : (0:ℝ)<1048576),lt_div_iff₀ hp]
  exact (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp hd

end NHBandPoisson
