module

public import NHBandPoisson.CrossoverChannelWickRetainedSum
public import NHBandPoisson.CrossoverWickBlockVectorIntervalProjection

/-! Block sums of distinct innovation coordinates are orthogonal
linear scores of the flattened Gaussian block. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossoverGaussianChannelBlockWeight (d : ℕ) (a : I) (z : Fin (d * Fintype.card I)) : ℝ :=
  if ((crossoverInnovationChannelIndex I d).symm z).2 = a then 1 else 0

theorem sum_mul_crossoverGaussianChannelBlockWeight_eq_zero (d : ℕ) {a b : I} (hab : a ≠ b) :
    (∑ z, crossoverGaussianChannelBlockWeight d a z * crossoverGaussianChannelBlockWeight d b z) = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  unfold crossoverGaussianChannelBlockWeight
  split_ifs with h₁ h₂
  · exact (hab (h₁.symm.trans h₂)).elim
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

theorem sum_sq_crossoverGaussianChannelBlockWeight (d : ℕ) (a : I) :
    (∑ z, (crossoverGaussianChannelBlockWeight d a z)^2) = (d : ℝ) := by
  rw [← (crossoverInnovationChannelIndex I d).sum_comp]
  simp only [Fintype.sum_prod_type, crossoverGaussianChannelBlockWeight, Equiv.symm_apply_apply]
  have h : (∑ b : I, (if b = a then 1 else (0:ℝ))^2) = 1 := by
    simp only [ite_pow, one_pow, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact Finset.sum_ite_eq' Finset.univ a 1 |>.trans (ite_eq_left (Finset.mem_univ _))
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem crossoverGaussianLinearScore_channelBlockWeight_eq (d : ℕ) (a : I)
    (x : Fin (d * Fintype.card I) → ℝ) :
    crossoverGaussianLinearScore (crossoverGaussianChannelBlockWeight d a) x =
      ∑ i, x (crossoverInnovationChannelIndex I d (i,a)) := by
  unfold crossoverGaussianLinearScore
  let E := crossoverInnovationChannelIndex I d
  have he (p : Fin d × I) : crossoverGaussianChannelBlockWeight d a (E p) * x (E p) =
      if p.2 = a then x (E p) else 0 := by
    change (if (E.symm (E p)).2 = a then 1 else (0 : ℝ)) * x (E p) = _
    rw [E.symm_apply_apply]
    split_ifs <;> simp
  calc
    _ = ∑ p : Fin d × I, crossoverGaussianChannelBlockWeight d a (E p) * x (E p) :=
      (E.sum_comp (fun j ↦ crossoverGaussianChannelBlockWeight d a j * x j)).symm
    _ = _ := by simp only [he, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ite_true, E]

end NHBandPoisson
