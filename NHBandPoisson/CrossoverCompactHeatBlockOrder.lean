module

public import NHBandPoisson.CrossoverCompactHeatBlockProducts
public import NHBandPoisson.GinibreSpectralBridgePrefixMoments

/-! Products of consecutive blocks preserve the ordered total product,
including for noncommuting compact increments. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {G : Type*} [Group G]

set_option maxHeartbeats 6900000 in
theorem ginibreOrderedFinProduct_crossoverCompactHeatBlockProducts (m : ℕ)
    (d : Fin m→ℕ) (x : Fin (∑ i,d i)→G) :
    ginibreOrderedFinProduct (crossoverCompactHeatBlockProducts d x)=ginibreOrderedFinProduct x := by
  induction m with
  | zero =>
    have hz : (∑ i,d i)=0 := by simp
    rw [ginibreOrderedFinProduct_zero,← ginibreOrderedFinProduct_cast hz.symm x,ginibreOrderedFinProduct_zero]
  | succ m ih =>
    let d₀ (i : Fin m) := d i.castSucc
    let L := ∑ i,d₀ i
    let N := d (Fin.last m)
    let J := ∑ i,d i
    have hSize : L+N=J := (Fin.sum_univ_castSucc d).symm
    let X : Fin L→G := fun j ↦ x (Fin.cast hSize (Fin.castAdd N j))
    let Y : Fin N→G := fun j ↦ x (Fin.cast hSize (Fin.natAdd L j))
    have hX (i : Fin m) (j : Fin (d₀ i)) :
        finSigmaFinEquiv (n:=d) ⟨i.castSucc,j⟩ =
          Fin.cast hSize (Fin.castAdd N (finSigmaFinEquiv (n:=d₀) ⟨i,j⟩)) := by
      apply Fin.ext
      simp only [finSigmaFinEquiv_apply,Fin.val_cast,Fin.val_castAdd]
      rfl
    have hY (j : Fin N) :
        finSigmaFinEquiv (n:=d) ⟨Fin.last m,j⟩=Fin.cast hSize (Fin.natAdd L j) := by
      apply Fin.ext
      simp only [finSigmaFinEquiv_apply,Fin.val_cast,Fin.val_natAdd]
      rfl
    have hA : Fin.append X Y=x ∘ Fin.cast hSize := by
      unfold X Y
      exact Fin.append_castAdd_natAdd (f:=x ∘ Fin.cast hSize)
    have hB : crossoverCompactHeatBlockProducts d x =
        Fin.snoc (crossoverCompactHeatBlockProducts d₀ X) (ginibreOrderedFinProduct Y) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        unfold crossoverCompactHeatBlockProducts Y
        apply congrArg ginibreOrderedFinProduct
        exact funext fun j ↦ congrArg x (hY j)
      · rw [Fin.snoc_castSucc]
        unfold crossoverCompactHeatBlockProducts X
        apply congrArg ginibreOrderedFinProduct
        exact funext fun u ↦ congrArg x (hX j u)
    rw [hB,ginibreOrderedFinProduct_snoc,ih,← ginibreOrderedFinProduct_append,hA,
      ginibreOrderedFinProduct_cast]

end NHBandPoisson
