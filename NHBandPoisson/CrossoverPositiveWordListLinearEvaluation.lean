module

public import NHBandPoisson.CrossoverPositiveCriticalWordLists
public import NHBandPoisson.CrossoverPositiveTraceWalkReadout
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A linear evaluation of the critical coefficient can be performed
on the computable list of words with their multiplicities. -/

@[expose] public section

open scoped BigOperators
open Polynomial

namespace NHBandPoisson

def crossoverPositiveReadWordList (j : ℕ) (w : List (Fin 6)) : Fin j→Fin 6 :=
  fun i ↦ w.getD i.val 0

theorem crossoverPositiveReadWordList_ofFn {j : ℕ} (w : Fin j→Fin 6) :
    crossoverPositiveReadWordList j (List.ofFn w)=w := by
  funext i
  unfold crossoverPositiveReadWordList
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

theorem sum_crossoverPositiveCriticalWordCoefficient_eq_list {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (j : ℕ) (f : (Fin j→Fin 6)→M) :
    let Q := (crossoverPositiveCriticalActionWordPolynomial.coeff j).coeff
    (∑ w : Fin j→Fin 6,Q (crossoverPositiveWordTuple w) • f w)=
      ((crossoverPositiveCriticalActionWordList j).map
        (fun p ↦ p.1 • f (crossoverPositiveReadWordList j p.2))).sum := by
  intro Q
  let F (w : CrossoverPositiveWord) := f (crossoverPositiveReadWordList j (FreeMonoid.toList w))
  let G := ((Finsupp.linearCombination ℚ F).toAddMonoidHom).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hSub : Q.support⊆Finset.univ.map (crossoverPositiveWordTuple (j:=j)) := fun w hw ↦
    mem_finset_map_crossoverPositiveWordTuple (length_of_mem_crossoverPositiveCriticalActionWordSupport j w hw)
  calc
    _ = G (crossoverPositiveCriticalActionWordPolynomial.coeff j) := by
      change _=Finsupp.linearCombination ℚ F Q
      rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hSub _ (by simp),Finset.sum_map]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change Q (crossoverPositiveWordTuple w) • f w=
        Q (crossoverPositiveWordTuple w) • f (crossoverPositiveReadWordList j (List.ofFn w))
      rw [crossoverPositiveReadWordList_ofFn]
    _ = G (crossoverPositiveWordListValue (crossoverPositiveCriticalActionWordList j)) := by
      rw [crossoverPositiveCriticalActionWordList_value]
    _ = _ := by
      unfold crossoverPositiveWordListValue
      rw [map_list_sum]
      simp only [List.map_map]
      congr 1
      refine congrArg (fun g ↦ List.map g (crossoverPositiveCriticalActionWordList j)) ?_
      funext p
      change Finsupp.linearCombination ℚ F (Finsupp.single (FreeMonoid.ofList p.2) p.1)=_
      rw [Finsupp.linearCombination_single]
      rfl

end NHBandPoisson
