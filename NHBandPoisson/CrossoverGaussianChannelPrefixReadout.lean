module

public import NHBandPoisson.CrossoverGaussianChannelBlockWeights
public import NHBandPoisson.CrossoverGaussianCompleteBlockPrefix

/-! Each labeled innovation has a complete-block partial sum given
by its own linear block score in the common Gaussian block. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem crossoverCompleteBlockPrefixEval_channel_eq_block_sums
    (L : ℕ) {d : ℕ} (hd : 0 < d) (a : I) (t : unitInterval) (x : ℕ → ℝ) :
    crossoverCompleteBlockPrefixEval L d t (fun i ↦ crossoverFiniteChannelInnovations I L x (i,a)) =
      (Real.sqrt L)⁻¹ * ∑ j ∈ Finset.range (crossoverBlockGridIndex L d t),
        crossoverGaussianLinearScore (crossoverGaussianChannelBlockWeight d a)
          (crossoverGaussianBlock (d * Fintype.card I) x j) := by
  let y (i : ℕ) := x (i * Fintype.card I + (Fintype.equivFin I a).val)
  have h (i : Fin L) : crossoverFiniteChannelInnovations I L x (i,a) = crossoverFiniteInnovations L y i := by
    unfold crossoverFiniteChannelInnovations crossoverFiniteInnovations y
    rw [crossoverInnovationChannelIndex_val]
  simp_rw [h]
  rw [crossoverCompleteBlockPrefixEval_eq_block_sums L hd t y]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [crossoverGaussianLinearScore_channelBlockWeight_eq]
  unfold crossoverGaussianLinearScore
  simp only [one_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold crossoverGaussianBlock y
  rw [crossoverInnovationChannelIndex_val]
  congr 1
  ring

end NHBandPoisson
