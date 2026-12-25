module

public import NHBandPoisson.CrossoverPositiveNonemptyWordProduct
public import NHBandPoisson.CrossoverPositiveWalkWords
public import NHBandPoisson.CrossoverPositiveQuarticSparseArithmetic

/-! An individual quartic walk has at most sixteen candidate words.
The critical constants can be evaluated using only those words. -/

@[expose] public section

open scoped BigOperators QuadraticAlgebra

namespace NHBandPoisson

def crossoverPositiveQuarticDirectListArithmetic {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (v c : R) (u : Fin 4→Fin k) : R :=
  ((crossoverFiniteWalkList 2 4).map fun s ↦
    let w := crossoverPositiveWalkWord u s
    algebraMap ℚ R (crossoverPositiveFastWordCoefficient (List.ofFn w))*
      crossoverPositiveQuarticWordArithmetic k v c w u).sum

theorem crossoverPositiveQuarticDirectListArithmetic_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (v c : R) (u : Fin 4→Fin k) :
    crossoverPositiveQuarticDirectListArithmetic k v c u=crossoverPositiveQuarticListArithmetic k v c u := by
  let f := (fun w : Fin 4→Fin 6 ↦ crossoverPositiveQuarticWordArithmetic k v c w u)
  let a (w : Fin 4→Fin 6) := algebraMap ℚ R (crossoverPositiveDirectWordCoefficient (List.ofFn w))
  have h := sum_crossoverPositiveCriticalWordCoefficient_eq_list 4 f
  simp only [Algebra.smul_def] at h
  have hWord (w : Fin 4→Fin 6) :
      (crossoverPositiveCriticalActionWordPolynomial.coeff 4).coeff (crossoverPositiveWordTuple w)=
        crossoverPositiveDirectWordCoefficient (List.ofFn w) :=
    coeff_crossoverPositiveCriticalActionWordPolynomial_eq_direct 4 w
  rw [crossoverPositiveQuarticDirectListArithmetic,sum_crossoverFiniteWalkList]
  simp only [crossoverPositiveFastWordCoefficient_eq]
  change (∑ s,a (crossoverPositiveWalkWord u s)*f (crossoverPositiveWalkWord u s))=_
  rw [← sum_crossoverPositiveWalkWord u (fun w ↦ a w*f w)]
  · simpa only [hWord,a,crossoverPositiveQuarticListArithmetic] using h
  · intro w i hBad
    unfold f
    rw [crossoverPositiveQuarticWordArithmetic_eq_zero_of_missing_entry v c w u i
      (crossoverPositiveRationalTraceEntry_eq_zero_of_shape _ _ _ hBad),mul_zero]

def crossoverPositiveQuarticDirectCriticalRankArithmetic (k : ℕ) : CrossoverCriticalRootAlgebra :=
  let v := algebraMap ℚ CrossoverCriticalRootAlgebra (3/2)*ω
  let c := (ω-2)*v
  ((crossoverFiniteWalkList k 4).map (crossoverPositiveQuarticDirectListArithmetic k v c)).sum

theorem crossoverPositiveQuarticDirectCriticalRankArithmetic_eq (k : ℕ) :
    crossoverPositiveQuarticDirectCriticalRankArithmetic k=crossoverPositiveQuarticCriticalRankArithmetic k := by
  unfold crossoverPositiveQuarticDirectCriticalRankArithmetic crossoverPositiveQuarticCriticalRankArithmetic
    crossoverPositiveQuarticRankArithmetic
  dsimp only
  congr 1
  apply List.map_congr_left
  intro u _
  exact crossoverPositiveQuarticDirectListArithmetic_eq _ _ _ u

end NHBandPoisson
