module

public import NHBandPoisson.CrossoverFilteredAdjacentReadout
public import NHBandPoisson.CrossoverWickTripleExpansion

/-! The covariance of two filtered real coordinates is the exact
contraction of the corresponding finite innovation linear forms. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

theorem crossoverInnovationMonomialMean_pair (a b : I) :
    crossoverInnovationMonomialMean ![a, b] = if a = b then 1 else 0 := by
  have hCount (i : I) : crossoverInnovationMultiplicity ![a, b] i =
      (if a = i then 1 else 0) + (if b = i then 1 else 0) := by
    unfold crossoverInnovationMultiplicity
    rw [Finset.card_filter, Fin.sum_univ_two]
    rfl
  have h₁ : crossoverGaussianMoment 1 = 0 := by
    simp [crossoverGaussianMoment, integral_id_gaussianReal]
  have h₂ : crossoverGaussianMoment 2 = 1 := by
    unfold crossoverGaussianMoment
    rw [show (2 : ℕ) = 0 + 2 by decide, integral_pow_crossoverStdGaussian_recurrence]
    simp
  unfold crossoverInnovationMonomialMean
  simp only [hCount]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, Finset.prod_eq_single a]
    · simp [h₂]
    · intro i _ h
      simp [Ne.symm h]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hab, Finset.prod_eq_zero (Finset.mem_univ a)]
    simp [Ne.symm hab, h₁]

theorem crossoverFilteredCoordinateMonomialMean_pair_eq_contraction
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ → ℝ) (a b : ℕ) (u v : I) (i : J) :
    crossoverFilteredCoordinateMonomialMean e T w ![a, b] ![u, v] i =
      crossoverInnovationContraction T w (fun l ↦ ((e^(l+a)) i, u)) (fun l ↦ ((e^(l+b)) i, v)) := by
  unfold crossoverFilteredCoordinateMonomialMean crossoverInnovationContraction
  rw [← (finTwoArrowEquiv (↥T)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_two]
  rw [← Finset.sum_coe_sort (s := T)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_coe_sort (s := T)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h : (fun k : Fin 2 ↦ ((e ^ ((((finTwoArrowEquiv (↥T)).symm (l,m)) k).val + (![a,b] : Fin 2 → ℕ) k)) i,
      (![u,v] : Fin 2 → I) k)) = ![((e^(l.val+a)) i, u), ((e^(m.val+b)) i, v)] := by
    funext k
    fin_cases k <;> rfl
  rw [h, crossoverInnovationMonomialMean_pair]
  split_ifs <;> simp [finTwoArrowEquiv]

end NHBandPoisson
