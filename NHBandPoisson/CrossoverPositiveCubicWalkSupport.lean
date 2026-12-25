module

public import NHBandPoisson.CrossoverPositiveCubicContraction
public import NHBandPoisson.CrossoverPositiveWalkWords

/-! In the two cubic traces, incompatible letters give zero in both
crossing contractions. Thus each walk has only eight candidate words. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

local notation "W" => (Fin 3→Fin 6)
local notation "U[" k "]" => (Fin 3→Fin k)

private theorem crossoverPositiveCubicCrossingRational_eq_zero_left {k : ℕ}
    (w w' : W) (u u' : U[k]) (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (h : (crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape (w i)) (u i) (u (i+1))).1=0) :
    crossoverPositiveCubicCrossingRational w w' u u' σ=0 := by
  have hProd (b : Bool) : (∏ j,crossoverPositiveCrossingEntryRational b
      (w j) (w' (σ j)) (u j) (u (j+1)) (u' (σ j)) (u' (σ j+1)))=0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [crossoverPositiveCrossingEntryRational,h]
  simp only [crossoverPositiveCubicCrossingRational,hProd,add_zero,zero_div]

private theorem crossoverPositiveCubicCrossingRational_eq_zero_right {k : ℕ}
    (w w' : W) (u u' : U[k]) (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (h : (crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape (w' i)) (u' i) (u' (i+1))).1=0) :
    crossoverPositiveCubicCrossingRational w w' u u' σ=0 := by
  have hProd (b : Bool) : (∏ j,crossoverPositiveCrossingEntryRational b
      (w j) (w' (σ j)) (u j) (u (j+1)) (u' (σ j)) (u' (σ j+1)))=0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_
    simp [crossoverPositiveCrossingEntryRational,h]
  simp only [crossoverPositiveCubicCrossingRational,hProd,add_zero,zero_div]

theorem crossoverPositiveCubicPairedWalkWeight_eq_site_sums (k : ℕ) (v r : ℝ)
    (u : Fin 3⊕Fin 3→Fin k) :
    let Q := (crossoverPositiveCriticalActionWordPolynomial.coeff 3).coeff
    let u₁ := u ∘ Sum.inl
    let u₂ := u ∘ Sum.inr
    crossoverPositiveCubicPairedWalkWeight k v r u=v^3*∑ a : Fin 3→Fin 2,∑ b : Fin 3→Fin 2,
      let w := crossoverPositiveWalkWord u₁ a
      let w' := crossoverPositiveWalkWord u₂ b
      (Q (crossoverPositiveWordTuple w):ℝ)*(Q (crossoverPositiveWordTuple w'):ℝ)*
        crossoverPositiveCubicContractedPair r w w' u₁ u₂ := by
  intro Q u₁ u₂
  rw [crossoverPositiveCubicPairedWalkWeight_eq_contractedPairs]
  congr 1
  let F (w w' : W) := (Q (crossoverPositiveWordTuple w):ℝ)*(Q (crossoverPositiveWordTuple w'):ℝ)*
    crossoverPositiveCubicContractedPair r w w' u₁ u₂
  change (∑ w,∑ w',F w w')=∑ a,∑ b,F (crossoverPositiveWalkWord u₁ a) (crossoverPositiveWalkWord u₂ b)
  rw [sum_crossoverPositiveWalkWord u₁ (fun w ↦ ∑ w',F w w')]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    apply sum_crossoverPositiveWalkWord u₂
    intro w' i h
    have hE := crossoverPositiveRationalTraceEntry_eq_zero_of_shape _ _ _ h
    simp only [F,crossoverPositiveCubicContractedPair,crossoverPositiveCubicCrossingRational_eq_zero_right _ _ _ _ _ i hE,
      Rat.cast_zero,mul_zero,Finset.sum_const_zero]
  · intro w i h
    have hE := crossoverPositiveRationalTraceEntry_eq_zero_of_shape _ _ _ h
    simp only [F,crossoverPositiveCubicContractedPair,crossoverPositiveCubicCrossingRational_eq_zero_left _ _ _ _ _ i hE,
      Rat.cast_zero,mul_zero,Finset.sum_const_zero]

end NHBandPoisson
