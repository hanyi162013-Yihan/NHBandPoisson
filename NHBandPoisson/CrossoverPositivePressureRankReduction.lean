module

public import NHBandPoisson.CrossoverPositiveCubicRankPattern
public import NHBandPoisson.CrossoverPositivePressureContraction
public import NHBandPoisson.CrossoverRankThreePressure

/-! For the actual critical positive pressure, the three finite
rank values determine the pressure at all positive ranks. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem crossoverPositivePressure_critical_eq_of_three_ranks
    (h₁ : crossoverPositivePressure 0 0=7/48)
    (h₂ : crossoverPositivePressure 1 0=5/3)
    (h₃ : crossoverPositivePressure 2 0=95/16) (k : ℕ) :
    crossoverPositivePressure k 0=(11*((k+1:ℕ):ℝ)^3-4*((k+1:ℕ):ℝ))/48 := by
  let v := 3*Real.sqrt 3/2
  let r := Real.sqrt 3-2
  let F n := crossoverPositiveQuarticWalkWeight n v (r*v)
  let G n := crossoverPositiveCubicPairedWalkWeight n v r
  let Q (n : ℕ) := ∑ u : Fin 4→Fin n,F n u
  let C (n : ℕ) := ∑ u : Fin 3⊕Fin 3→Fin n,G n u
  let p (n : ℕ) := -Q n+C n/2
  have hp (j : ℕ) : crossoverPositivePressure j 0=p (j+1) := by
    unfold crossoverPositivePressure
    rw [crossoverStationaryQuarticMean_critical_eq_walk_sum,crossoverPositiveWickVariance_critical_eq_wordVariance,
      crossoverPositiveWordWickVariance_eq_paired_walks]
  have hQ (n : ℕ) : Q n=∑ j∈Finset.range 4,(n.choose j:ℝ)*crossoverOrderPatternCoefficient F j :=
    sum_crossoverQuarticTracePattern_binomial F (fun e u ↦ crossoverPositiveQuarticWalkWeight_embedding e _ _ u)
      (fun n u h ↦ crossoverPositiveQuarticWalkWeight_eq_zero_of_edge_distinct n _ _ u h) n
  have hC (n : ℕ) : C n=∑ j∈Finset.range 4,(n.choose j:ℝ)*crossoverOrderPatternCoefficient G j :=
    sum_crossoverCubicTracePattern_binomial G (fun e u ↦ crossoverPositiveCubicPairedWalkWeight_embedding e _ _ u)
      (fun n u h ↦ crossoverPositiveCubicPairedWalkWeight_eq_zero_of_no_matching n _ _ u h) n
  have hP (n : ℕ) : p n=∑ j∈Finset.range 4,(n.choose j:ℝ)*
      (-crossoverOrderPatternCoefficient F j+crossoverOrderPatternCoefficient G j/2) := by
    dsimp only [p]
    rw [hQ,hC,div_eq_mul_inv,Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h₀ : p 0=0 := by
    have : IsEmpty (Fin 4→Fin 0) := ⟨fun u ↦ Fin.elim0 (u 0)⟩
    have : IsEmpty (Fin 3⊕Fin 3→Fin 0) := ⟨fun u ↦ Fin.elim0 (u (Sum.inl 0))⟩
    simp [p,Q,C]
  rw [hp]
  exact crossoverPositiveCriticalPressure_eq_of_rankThree p _ hP h₀
    ((hp 0).symm.trans h₁) ((hp 1).symm.trans h₂) ((hp 2).symm.trans h₃) (k+1)

end NHBandPoisson
