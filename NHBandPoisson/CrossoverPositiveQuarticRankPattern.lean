module

public import NHBandPoisson.CrossoverPositiveQuarticWalkContraction
public import NHBandPoisson.CrossoverPositiveTraceEntryEmbedding
public import NHBandPoisson.CrossoverWickTraceSupport

/-! The actual critical positive quartic uses at most three distinct
indices after contraction. Its rank dependence is in the binomial
basis through degree three. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k

def crossoverPositiveTraceComponentEdge {k : ℕ} : K[k]→Finset (Fin k)
  | .inl i => {i}
  | .inr (.inl p) | .inr (.inr p) => {p.1,p.2.val}

theorem crossoverPositiveTraceComponentEdge_wordEntry {k : ℕ} (l : Fin 6) (i j : Fin k) (b : Fin 2)
    (h : crossoverPositiveWordEntryWeight l i j b≠0) :
    crossoverPositiveTraceComponentEdge (crossoverPositiveWordEntryIndex l i j b).2=({i,j}:Finset (Fin k)) := by
  unfold crossoverPositiveWordEntryWeight crossoverPositiveWordEntryIndex at *
  change (crossoverPositiveTraceEntry (crossoverPositiveWordShape l) i j).1*
    crossoverOrientedComponentRealWeight (crossoverPositiveTraceEntry (crossoverPositiveWordShape l) i j).2 b≠0 at h
  have h₀ : (crossoverPositiveTraceEntry (crossoverPositiveWordShape l) i j).1≠0 :=
    fun hz ↦ h (by rw [hz,zero_mul])
  generalize crossoverPositiveWordShape l=d at h₀ ⊢
  fin_cases d
  · by_cases hi : i=j
    · subst j
      simp [crossoverPositiveTraceEntry,crossoverOrientedComponentRealLabel,crossoverPositiveTraceComponentEdge]
    · exfalso
      exact h₀ (by simp [crossoverPositiveTraceEntry,hi])
  · by_cases hi : j < i
    · fin_cases b <;> simp [crossoverPositiveTraceEntry,crossoverOrientedComponentRealLabel,
        crossoverPositiveTraceComponentEdge,hi,Finset.pair_comm]
    · exfalso
      exact h₀ (by simp [crossoverPositiveTraceEntry,hi])
  · by_cases hi : i < j
    · fin_cases b <;> simp [crossoverPositiveTraceEntry,crossoverOrientedComponentRealLabel,
        crossoverPositiveTraceComponentEdge,hi]
    · exfalso
      exact h₀ (by simp [crossoverPositiveTraceEntry,hi])

theorem crossoverPositiveQuarticWalkWeight_embedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (v c : ℝ) (u : Fin 4→Fin m) :
    crossoverPositiveQuarticWalkWeight n v c (e ∘ u)=crossoverPositiveQuarticWalkWeight m v c u := by
  have hIdx (l : Fin 6) (i j : Fin m) (b : Fin 2) :
      (crossoverPositiveWordEntryIndex l (e i) (e j) b).swap=
        Prod.map (crossoverTraceComponentEmbedding e) id (crossoverPositiveWordEntryIndex l i j b).swap := by
    rw [crossoverPositiveWordEntryIndex_embedding]
    rfl
  simp only [crossoverPositiveQuarticWalkWeight,crossoverPositiveQuarticWordPairing,
    crossoverGaussianComplexQuarticPairing,Function.comp_apply,
    crossoverPositiveWordEntryWeight_embedding,hIdx,crossoverAdjacentFrameCovariance_embedding]

set_option maxHeartbeats 6400000 in
theorem crossoverPositiveQuarticWalkWeight_eq_zero_of_edge_distinct
    (k : ℕ) (v c : ℝ) (u : Fin 4→Fin k)
    (h : ∀ i j : Fin 4,i≠j → crossoverTraceEdge u i≠crossoverTraceEdge u j) :
    crossoverPositiveQuarticWalkWeight k v c u=0 := by
  have hPair (w : Fin 4→Fin 6) : crossoverPositiveQuarticWordPairing k v c w u=0 := by
    unfold crossoverPositiveQuarticWordPairing crossoverGaussianComplexQuarticPairing
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    let W (i : Fin 4) := crossoverPositiveWordEntryWeight (w i) (u i) (u (i+1)) (b i)
    let I (i : Fin 4) := (crossoverPositiveWordEntryIndex (w i) (u i) (u (i+1)) (b i)).swap
    let A := crossoverAdjacentFrameCovariance K[k] v c
    change (∏ i,W i)*((A (I 0) (I 1)*A (I 2) (I 3)+A (I 0) (I 2)*A (I 1) (I 3)+
      A (I 0) (I 3)*A (I 1) (I 2):ℝ):ℂ)=0
    by_cases hW : (∏ i,W i)=0
    · rw [hW,zero_mul]
    have hE (i : Fin 4) : crossoverPositiveTraceComponentEdge (I i).1=crossoverTraceEdge u i :=
      crossoverPositiveTraceComponentEdge_wordEntry (w i) (u i) (u (i+1)) (b i)
        (fun hz ↦ hW (Finset.prod_eq_zero (Finset.mem_univ i) hz))
    have hA (i j : Fin 4) (hne : i≠j) : A (I i) (I j)=0 := by
      unfold A crossoverAdjacentFrameCovariance
      apply ite_eq_right
      intro hi
      apply h i j hne
      rw [← hE i,← hE j,hi]
    rw [hA 0 1 (by decide),hA 0 2 (by decide),hA 0 3 (by decide)]
    simp
  simp [crossoverPositiveQuarticWalkWeight,hPair]

theorem crossoverStationaryQuarticMean_critical_eq_binomial (k : ℕ) :
    let v := 3*Real.sqrt 3/2
    let c := (Real.sqrt 3-2)*v
    let F (n : ℕ) := crossoverPositiveQuarticWalkWeight n v c
    crossoverStationaryQuarticMean k 0=
      ∑ j∈Finset.range 4,((k+1).choose j:ℝ)*crossoverOrderPatternCoefficient F j := by
  intro v c F
  rw [crossoverStationaryQuarticMean_critical_eq_walk_sum]
  exact sum_crossoverQuarticTracePattern_binomial F
    (fun e u ↦ crossoverPositiveQuarticWalkWeight_embedding e v c u)
    (fun n u h ↦ crossoverPositiveQuarticWalkWeight_eq_zero_of_edge_distinct n v c u h) (k+1)

end NHBandPoisson
