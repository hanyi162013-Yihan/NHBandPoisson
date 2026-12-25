module

public import NHBandPoisson.PathAllocationSlots
public import NHBandPoisson.KernelAllocationWeight

/-! Convert supported factorial table weights to the independent
Poisson and three-cell multinomial row weights. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def kernelReferenceTableProduct (t : ℝ) (l A : Fin (n+1) → ℕ)
    (B : Fin (n+1) → Fin (n+1) → ℕ) : ℝ :=
  ∏ b, kernelPoissonWeight t (l b) * kernelMultinomialWeight (A b) (pathNominalRow B b)

theorem kernelAllocationWeight_eq_nominalRow (t : ℝ) (l A : ℕ)
    (B : Fin (n+1) → Fin (n+1) → ℕ) (b : Fin (n+1))
    (hs : ∀ j, ¬OpenAdjacent b j → B b j=0) :
    ((3*t)^l / (l.factorial : ℝ)) * ((A.factorial : ℝ) / ∏ j, (B b j).factorial) =
      (Real.exp t * (3 : ℝ)^(l+A)) * (kernelPoissonWeight t l * kernelMultinomialWeight A (pathNominalRow B b)) := by
  rw [← prod_factorial_pathNominalRow B b hs]
  exact kernelAllocationWeight_eq_reference t l A (pathNominalRow B b)

/-- Conversion of every row introduces a factor independent of the table.
The exponent of three is the total of the forced and unforced capacities. -/
theorem prod_kernelAllocationWeight_eq_reference (t : ℝ) (l A : Fin (n+1) → ℕ)
    (B : Fin (n+1) → Fin (n+1) → ℕ) (hs : ∀ b j, ¬OpenAdjacent b j → B b j=0) :
    (∏ b, ((3*t)^(l b) / ((l b).factorial : ℝ)) * ((A b).factorial / ∏ j, ((B b j).factorial : ℝ))) =
      ((Real.exp t)^(n+1) * (3 : ℝ)^(∑ b, (l b+A b))) * kernelReferenceTableProduct t l A B := by
  have h (b : Fin (n+1)) :
      ((3*t)^(l b) / ((l b).factorial : ℝ)) * ((A b).factorial / ∏ j, ((B b j).factorial : ℝ)) =
      (Real.exp t * (3 : ℝ)^(l b+A b)) *
        (kernelPoissonWeight t (l b) * kernelMultinomialWeight (A b) (pathNominalRow B b)) := by
    simpa only [Nat.cast_prod] using kernelAllocationWeight_eq_nominalRow t (l b) (A b) B b (hs b)
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

end NHBandPoisson
