module

public import NHBandPoisson.FlatScoreLinear
public import NHBandPoisson.GibbsScoreTail

/-! Directions in the score bound which test sums over prescribed bonds. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

/-- The centered indicator of a set of bonds, as a zero-sum direction. -/
noncomputable def centeredIndicatorDirection {ℓ : ℕ} (s : Finset (Fin ℓ)) : RingIncrements ℓ :=
  ∑ j ∈ s, centeredCoordinateDirection j

theorem dot_centeredIndicatorDirection {ℓ : ℕ} (s : Finset (Fin ℓ)) (y : RingIncrements ℓ) :
    (∑ i, y.val i * (centeredIndicatorDirection s).val i) = ∑ j ∈ s, y.val j := by
  have he (i : Fin ℓ) : (centeredIndicatorDirection s).val i =
      ∑ j ∈ s, (centeredCoordinateDirection j).val i := by
    have h := congrFun (map_sum (incrementHyperplane ℓ).subtype
      (fun j ↦ centeredCoordinateDirection j) s) i
    simpa only [centeredIndicatorDirection, Submodule.subtype_apply, Finset.sum_apply] using h
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ i : Fin ℓ, y.val i * ((if i = j then 1 else 0) - (ℓ : ℝ)⁻¹)) = y.val j
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.sum_mul]
  rw [show (∑ i, y.val i) = 0 from y.property, zero_mul, sub_zero]

/-- Invert the flat Hessian on a centered indicator to test the sum over a set
of bonds. The squared norm of this direction is bounded by the number of bonds
times the square of the reciprocal coercivity constant. -/
theorem exists_flatScoreDirection_for_sum {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hbulk : q ≤ 1 - δ) {ℓ : ℕ} (s : Finset (Fin ℓ)) :
    ∃ v : RingIncrements ℓ,
      (∀ y : RingIncrements ℓ, (∑ i, v.val i * flatScoreLinear q ℓ y.val i) = ∑ j ∈ s, y.val j) ∧
        (∑ i, v.val i ^ 2) ≤ (s.card : ℝ) / (2 * δ / 9) ^ 2 := by
  let c : ℝ := 2 * δ / 9
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨v, hv⟩ := flatScoreOnRing_surjective hq hδ hδ₁ hbulk ℓ (centeredIndicatorDirection s)
  have he : flatScoreLinear q ℓ v.val = (centeredIndicatorDirection s).val := congrArg Subtype.val hv
  have htest (y : RingIncrements ℓ) :
      (∑ i, v.val i * flatScoreLinear q ℓ y.val i) = ∑ j ∈ s, y.val j := by
    rw [flatScoreLinear_symmetric, he, dot_centeredIndicatorDirection]
  refine ⟨v, htest, ?_⟩
  let Q := ∑ i, v.val i ^ 2
  have hQ₀ : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlow : c * Q ≤ ∑ j ∈ s, v.val j := by
    rw [← htest v]
    exact flatScoreLinear_coercive hq hδ.le hδ₁ hbulk v.val
  have hcs : (∑ j ∈ s, v.val j) ^ 2 ≤ (s.card : ℝ) * Q := by
    calc
      _ ≤ (∑ j ∈ s, v.val j ^ 2) * s.card := by
        simpa only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_mul_sq_le_sq_mul_sq s (fun j ↦ v.val j) (fun _ ↦ (1 : ℝ)))
      _ ≤ _ := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  change Q ≤ (s.card : ℝ) / c ^ 2
  by_cases hQ : Q = 0
  · rw [hQ]
    positivity
  · have hQp := lt_of_le_of_ne hQ₀ (Ne.symm hQ)
    have hs : (c * Q) ^ 2 ≤ (s.card : ℝ) * Q :=
      (pow_le_pow_left₀ (mul_nonneg hc.le hQ₀) hlow 2).trans hcs
    have hdiv : (c ^ 2 * Q) * Q ≤ (s.card : ℝ) * Q := by
      rw [show c ^ 2 * Q * Q = (c * Q) ^ 2 by ring]
      exact hs
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    rw [mul_comm]
    exact (mul_le_mul_iff_of_pos_right hQp).1 hdiv

theorem sum_abs_direction_le {ℓ : ℕ} (v : RingIncrements ℓ) :
    (∑ i, |v.val i|) ≤ Real.sqrt ((ℓ : ℝ) * ∑ i, v.val i ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin ℓ ↦ (1 : ℝ))
    (fun i ↦ |v.val i|)
  simpa only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using h

end NHBandPoisson
