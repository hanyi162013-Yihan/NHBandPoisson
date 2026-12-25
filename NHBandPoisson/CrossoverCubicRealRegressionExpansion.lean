module

public import NHBandPoisson.CrossoverFrameCubicShearHybrid

/-! Realification of a complex cubic sum preserves the site
cancellation in each of its eight real regression sums. -/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace NHBandPoisson

def crossoverComplexRealPart (i : Fin 2) (z : ℂ) : ℝ :=
  if i = 0 then z.re else z.im

theorem sum_crossoverComplexRealPart_eq (z : ℂ) :
    (∑ a : Fin 2, Complex.I ^ a.val * (crossoverComplexRealPart a z : ℂ)) = z := by
  rw [Fin.sum_univ_two]
  simp only [crossoverComplexRealPart, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    ite_true, one_mul]
  have h : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_right h, mul_comm Complex.I]
  exact Complex.re_add_im z

theorem norm_sum_mul_three_le_sum_abs_realParts {J : Type*} [Fintype J]
    (x y z : J → ℂ) :
    ‖∑ i, x i * y i * z i‖ ≤
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        |∑ i, crossoverComplexRealPart a (x i) * crossoverComplexRealPart b (y i) *
          crossoverComplexRealPart c (z i)| := by
  let P (a b c : Fin 2) := Complex.I ^ a.val * Complex.I ^ b.val * Complex.I ^ c.val
  let R (a b c : Fin 2) (i : J) :=
    crossoverComplexRealPart a (x i) * crossoverComplexRealPart b (y i) *
      crossoverComplexRealPart c (z i)
  have hLocal (i : J) : x i * y i * z i =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, P a b c * (R a b c i : ℂ) := by
    let A (v : ℂ) (a : Fin 2) := Complex.I ^ a.val * (crossoverComplexRealPart a v : ℂ)
    have hA (v : ℂ) : (∑ a, A v a) = v := sum_crossoverComplexRealPart_eq v
    have h (a b c : Fin 2) : P a b c * (R a b c i : ℂ) = A (x i) a * A (y i) b * A (z i) c := by
      push_cast [R]
      unfold P A
      ring
    symm
    simp only [h]
    calc
      _ = ∑ a, ∑ b, (A (x i) a * A (y i) b) * z i := by
        simp only [← Finset.mul_sum, hA]
      _ = ∑ a, (A (x i) a * y i) * z i := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hA]
      _ = x i * y i * z i := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hA]
  have hSum : (∑ i, x i * y i * z i) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, P a b c * ((∑ i, R a b c i : ℝ) : ℂ) := by
    calc
      _ = ∑ i, ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, P a b c * (R a b c i : ℂ) :=
        Finset.sum_congr rfl fun i _ ↦ hLocal i
      _ = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ i, P a b c * (R a b c i : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ = _ := by
        simp only [Complex.ofReal_sum, Finset.mul_sum]
  have hUnit (a b c : Fin 2) : ‖P a b c‖ = 1 := by simp [P, norm_pow]
  rw [hSum]
  calc
    _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ‖P a b c * ((∑ i, R a b c i : ℝ) : ℂ)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ norm_sum_le _ _)
    _ = _ := by simp only [Complex.norm_mul, hUnit, one_mul, Complex.norm_real, Real.norm_eq_abs, R]

end NHBandPoisson
