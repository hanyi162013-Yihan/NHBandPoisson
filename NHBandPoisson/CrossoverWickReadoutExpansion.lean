module

public import NHBandPoisson.CrossoverWickFilteredCovariance

/-! Expanding linear readouts of a filtered Wick triple recovers the
sum of elementary innovation Wick monomials. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem crossoverFilteredWickTriple_eq_readoutSum {I D : Type*}
    [Fintype I] [DecidableEq I] [Fintype D]
    (p : Fin 3→D→I) (w : Fin 3→D→ℝ) (x : I→ℝ) :
    crossoverFilteredWickTriple (fun i j ↦ ∑ d,if p i d=j then w i d else 0) x =
      ∑ d : Fin 3→D,(∏ i,w i (d i))*crossoverWickTriple (fun i ↦ p i (d i)) x := by
  classical
  let f (d : Fin 3→D) (u : Fin 3→I) :=
    (∏ i,if p i (d i)=u i then w i (d i) else 0)*crossoverWickTriple u x
  unfold crossoverFilteredWickTriple
  simp_rw [Fintype.prod_sum,Finset.sum_mul]
  change (∑ u,∑ d,f d u)=_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let q (i : Fin 3) := p i (d i)
  have hPoint (u : Fin 3→I) : f d u=
      if u=q then (∏ i,w i (d i))*crossoverWickTriple u x else 0 := by
    by_cases h : u=q
    · subst u
      simp [f,q]
    · rw [ite_eq_right h]
      have hn : ¬∀ i,q i=u i := fun hu ↦ h (funext fun i ↦ (hu i).symm)
      obtain ⟨i,hi⟩ := not_forall.mp hn
      have hz : (∏ j,if p j (d j)=u j then w j (d j) else 0)=0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      simp only [f,hz,zero_mul]
  simp [hPoint,q]

end NHBandPoisson
