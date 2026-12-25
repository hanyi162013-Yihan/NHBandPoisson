module

public import NHBandPoisson.CrossoverCompactBridgeCyclicScores

/-! A fixed truncated backward filter is a finite forward block score
after anchoring the block at its terminal site. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {L N : ℕ} [NeZero L] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sum_crossoverCyclicBlockScore_weighted_eq (hN : N+1≤L)
    (z : Fin L→E) (a b : ℝ) (F : E→ℝ) :
    (∑ i,crossoverCyclicBlockScore hN
      (fun x ↦ F (∑ j : Fin (N+1),(b*a^(N-j.val)) • x j)) z i)=
    ∑ i,F (b • ginibreCyclicGeometricSum (finRotate L).symm a (N+1) z i) := by
  let e := (finCycle (Fin.castLE hN (Fin.last N)) : Fin L ≃ Fin L)
  have hEnd (i : Fin L) : ginibreCyclicWindowIndex hN i (Fin.last N)=e i := by
    simp only [ginibreCyclicWindowIndex,e,finCycle_apply,add_comm]
  let g (i : Fin L) := F (b • ginibreCyclicGeometricSum (finRotate L).symm a (N+1) z i)
  calc
    _ = ∑ i,g (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      change F (∑ j : Fin (N+1),(b*a^(N-j.val)) • z (ginibreCyclicWindowIndex hN i j)) =
        F (b • ginibreCyclicGeometricSum (finRotate L).symm a (N+1) z (e i))
      apply congrArg F
      rw [← hEnd,ginibreCyclicGeometricSum,Finset.smul_sum,← Fin.sum_univ_eq_sum_range]
      let r (x : Fin (N+1)) : E :=
        (b*a^(N-x.val)) • z (ginibreCyclicWindowIndex hN i x)
      change (∑ j,r j)=_
      rw [← Equiv.sum_comp (Fin.revPerm (n:=N+1)) r]
      apply Finset.sum_congr rfl
      intro j _
      have hD : j.val≤(Fin.last N).val := by have := j.isLt; simp; omega
      rw [iterate_ginibreCyclicWindowIndex hN i (Fin.last N) _ hD,smul_smul]
      have hRev : Fin.revPerm j=⟨(Fin.last N).val-j.val,(Nat.sub_le _ _).trans_lt (Fin.last N).isLt⟩ := by
        apply Fin.ext
        simp [Fin.val_rev]
      rw [hRev]
      dsimp only [r]
      have hPow : N-((Fin.last N).val-j.val)=j.val := Nat.sub_sub_self (by simpa using hD)
      rw [hPow]
    _ = _ := Equiv.sum_comp e g

end NHBandPoisson
