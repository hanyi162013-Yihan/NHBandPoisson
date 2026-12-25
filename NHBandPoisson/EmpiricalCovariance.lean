module

public import NHBandPoisson.FiniteDrawMoments
public import NHBandPoisson.WeightedDifferenceMoment

/-! The Gram second moment of an empirical average, as used in Appendix B.2. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {I J : Type*} [Fintype I]

/-- The average of a complex function on an ordered sample. -/
noncomputable def drawAverage {d : ℕ} (F : I → ℂ) (f : Fin d → I) : ℂ :=
  (d : ℂ)⁻¹ * ∑ i, F (f i)

omit [Fintype I] in
theorem conj_drawAverage {d : ℕ} (F : I → ℂ) (f : Fin d → I) :
    conj (drawAverage F f) = drawAverage (fun i ↦ conj (F i)) f := by
  simp only [drawAverage, map_mul, map_inv₀, map_natCast, map_sum]

private theorem sum_diagonal_and_offDiagonal (d : ℕ) (hd : 0 < d) (a b : ℂ) :
    (∑ i : Fin d, ∑ j : Fin d, if i = j then a else b) =
      (d : ℂ) * (a + ((d : ℂ) - 1) * b) := by
  classical
  have h (i : Fin d) : (∑ j : Fin d, if i = j then a else b) =
      a + ((d : ℂ) - 1) * b := by
    let q (j : Fin d) := if i = j then a else b
    rw [← Finset.sum_erase_add Finset.univ q (Finset.mem_univ i)]
    have h₁ : (∑ j ∈ Finset.univ.erase i, q j) = (d - 1 : ℕ) • b := by
      calc
        _ = ∑ _j ∈ Finset.univ.erase i, b :=
          Finset.sum_congr rfl fun _ hj ↦ ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)
        _ = _ := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
    rw [h₁]
    simp only [q, ite_true, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, add_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The second moment of two functions evaluated on the same empirical
average is a product of means plus the population covariance divided by
the sample size. -/
theorem sum_drawAverage_mul {d : ℕ} (hd : 0 < d) (p F G : I → ℂ) (hp : ∑ i, p i = 1) :
    let A := ∑ i, p i * (F i * G i)
    let B := (∑ i, p i * F i) * ∑ i, p i * G i
    (∑ f : Fin d → I, drawProductWeight p f * (drawAverage F f * drawAverage G f)) =
      B + (d : ℂ)⁻¹ * (A - B) := by
  let A := ∑ i, p i * (F i * G i)
  let B := (∑ i, p i * F i) * ∑ i, p i * G i
  let q (f : Fin d → I) (i j : Fin d) := drawProductWeight p f * (F (f i) * G (f j))
  have hterm (f : Fin d → I) : drawProductWeight p f * (drawAverage F f * drawAverage G f) =
      ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) * ∑ i, ∑ j, q f i j := by
    unfold drawAverage q
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hpair (i j : Fin d) :
      (∑ f : Fin d → I, q f i j) = if i = j then A else B := by
    by_cases h : i = j
    · subst j
      simpa only [q, A, ite_true] using sum_drawProductWeight_one p hp i (fun x ↦ F x * G x)
    · simpa only [q, B, h, ite_false] using sum_drawProductWeight_two p hp i j h F G
  change _ = B + (d : ℂ)⁻¹ * (A - B)
  simp only [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun f i ↦ ∑ j, q f i j)]
  simp_rw [Finset.sum_comm (f := fun f j ↦ q f _ j), hpair]
  rw [sum_diagonal_and_offDiagonal d hd]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

/-- The vector average of a weighted sample. -/
noncomputable def drawVectorAverage {d : ℕ} (u : I → J → ℂ) (f : Fin d → I) : J → ℂ :=
  fun j ↦ drawAverage (fun i ↦ u i j) f

/-- The ordinary Gram moment of the empirical average contains only a
(1/d) copy of the centered population covariance. -/
theorem sum_drawVectorAverage_gram {d : ℕ} (hd : 0 < d) (p : I → ℝ)
    (hp : ∑ i, p i = 1) (u : I → J → ℂ) :
    (∑ f : Fin d → I, drawProductWeight p f •
      Matrix.vecMulVec (drawVectorAverage u f) (star (drawVectorAverage u f))) =
      Matrix.vecMulVec (weightedVectorMean p u) (star (weightedVectorMean p u)) +
      (d : ℝ)⁻¹ • weightedDifferenceMoment p u (-1) := by
  have hpc : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hp
  have hc (f : Fin d → I) : ((drawProductWeight p f : ℝ) : ℂ) = drawProductWeight (fun i ↦ (p i : ℂ)) f := by
    simp only [drawProductWeight, Complex.ofReal_prod]
  ext j k
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.star_def, hc, drawVectorAverage, conj_drawAverage, weightedDifferenceMoment,
    Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg, Complex.ofReal_inv,
    Complex.ofReal_natCast, weightedVectorMean, amplitudeMean, map_sum, map_mul, Complex.conj_ofReal]
  exact sum_drawAverage_mul hd _ _ _ hpc

end NHBandPoisson
