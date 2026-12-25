module

public import NHBandPoisson.CrossoverPositiveTraceWordDegree
public import NHBandPoisson.CrossoverTraceWalkExpansion

/-! A positive chart coefficient is a finite sum over words and closed
index walks of the same length as the coefficient. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k

def crossoverPositiveWordTuple {j : ℕ} : (Fin j→Fin 6) ↪ CrossoverPositiveWord :=
  ⟨fun f ↦ FreeMonoid.ofList (List.ofFn f),fun _ _ h ↦
    List.ofFn_injective (congrArg FreeMonoid.toList h)⟩

theorem mem_finset_map_crossoverPositiveWordTuple {j : ℕ} {w : CrossoverPositiveWord}
    (h : (FreeMonoid.toList w).length=j) :
    w∈Finset.univ.map (crossoverPositiveWordTuple (j:=j)) := by
  apply Finset.mem_map.mpr
  have hList (l : List (Fin 6)) (n : ℕ) (hn : l.length=n) :
      ∃ f : Fin n→Fin 6,List.ofFn f=l := by
    subst n
    exact ⟨l.get,List.ofFn_get l⟩
  obtain ⟨f,hf⟩ := hList (FreeMonoid.toList w) j h
  refine ⟨f,Finset.mem_univ _,?_⟩
  change FreeMonoid.ofList (List.ofFn f)=w
  rw [hf,FreeMonoid.ofList_toList]

theorem crossoverPositiveWordEvaluation_actionCoeff_eq_sum {k j : ℕ} (x y : X[k]) :
    let Q := (crossoverPositiveCriticalActionWordPolynomial.coeff j).coeff
    let T := crossoverPositiveFrameWordLetters x y
    crossoverPositiveWordEvaluation x y (crossoverPositiveCriticalActionWordPolynomial.coeff j)=
      ∑ w : Fin j→Fin 6,(Q (crossoverPositiveWordTuple w):ℂ) • (List.ofFn (T ∘ w)).prod := by
  intro Q T
  have hSub : Q.support⊆Finset.univ.map (crossoverPositiveWordTuple (j:=j)) := fun w hw ↦
    mem_finset_map_crossoverPositiveWordTuple (length_of_mem_crossoverPositiveCriticalActionWordSupport j w hw)
  unfold crossoverPositiveWordEvaluation
  rw [MonoidAlgebra.lift_apply]
  change Q.sum _=_
  rw [Finsupp.sum_of_support_subset _ hSub _ (by simp),Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Rat.cast_smul_eq_qsmul ℂ,FreeMonoid.lift_apply]
  change (Q (crossoverPositiveWordTuple w):ℂ) • ((List.ofFn w).map T).prod=_
  rw [List.map_ofFn]

theorem trace_coeff_crossoverFrameChartActionPolynomial_critical_walk_sum {k : ℕ}
    (x y : X[k]) (j : ℕ) (hj : j+1≠1) :
    let Q := (crossoverPositiveCriticalActionWordPolynomial.coeff (j+1)).coeff
    let T := crossoverPositiveFrameWordLetters x y
    ((crossoverFrameChartActionPolynomial 0 x y).coeff (j+1)).trace=
      ∑ w : Fin (j+1)→Fin 6, (Q (crossoverPositiveWordTuple w):ℂ)*
        (∑ v : Fin (j+1)→Fin k,∏ i,T (w i) (v i) (v (i+1))) := by
  intro Q T
  rw [trace_coeff_crossoverFrameChartActionPolynomial_critical_wordEvaluation x y (j+1) hj,
    crossoverPositiveWordEvaluation_actionCoeff_eq_sum,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Matrix.trace_smul,smul_eq_mul,trace_matrix_list_ofFn_prod_eq_walk_sum]
  rfl

end NHBandPoisson
