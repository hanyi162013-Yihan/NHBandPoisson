module

public import NHBandPoisson.CrossoverAdjacentGaussianWindow
public import NHBandPoisson.CrossoverCompactBridgeCyclicScores

/-! Adjacent truncated filtered values on the ring are read from one
forward window. The current value includes one new innovation. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {L N : ℕ} [NeZero L] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ginibreCyclicGeometricSum_succ_shift {J : Type*} (p : J→J) (a : ℝ) (N : ℕ)
    (z : J→E) (i : J) :
    ginibreCyclicGeometricSum p a (N+1) z i=z i+a • ginibreCyclicGeometricSum p a N z (p i) := by
  simp only [ginibreCyclicGeometricSum,Finset.sum_range_succ',pow_zero,Function.iterate_zero_apply,
    one_smul,Finset.smul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Function.iterate_succ_apply,pow_succ,smul_smul,mul_comm a]

theorem sum_crossoverCyclicBlockScore_adjacent_eq (hN : N+1≤L) (z : Fin L→E) (a b : ℝ) (F : E×E→ℝ) :
    (∑ i,crossoverCyclicBlockScore hN (F ∘ crossoverAdjacentWindowReadout a b) z i)=
      ∑ i,F (b • ginibreCyclicGeometricSum (finRotate L).symm a N z ((finRotate L).symm i),
        b • ginibreCyclicGeometricSum (finRotate L).symm a (N+1) z i) := by
  let e := (finCycle (Fin.castLE hN (Fin.last N)) : Fin L≃Fin L)
  let p : Fin L→Fin L := (finRotate L).symm
  let S (m : ℕ) := ginibreCyclicGeometricSum p a m z
  let g (i : Fin L) := F (b • S N (p i),b • S (N+1) i)
  have hEnd (i : Fin L) : ginibreCyclicWindowIndex hN i (Fin.last N)=e i := by
    simp only [ginibreCyclicWindowIndex,e,finCycle_apply,add_comm]
  calc
    _ = ∑ i,g (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      let f (j : Fin N) := crossoverBackwardWindowWeights a b j • z (ginibreCyclicWindowIndex hN i j.castSucc)
      have hFront : (∑ j,f j)=b • S N (p (e i)) := by
        rw [← Equiv.sum_comp (Fin.revPerm (n:=N)) f]
        simp only [S,ginibreCyclicGeometricSum,Finset.smul_sum,← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        have hRev : (Fin.revPerm j).val=N-1-j.val := by simp [Fin.val_rev]; omega
        have hj : j.val≤N-1 := by have := j.isLt; omega
        have hj' : j.val+1≤(Fin.last N).val := by simp
        have hIdx : p^[j.val] (p (e i))=ginibreCyclicWindowIndex hN i (Fin.revPerm j).castSucc := by
          rw [← Function.iterate_succ_apply,← hEnd]
          exact (iterate_ginibreCyclicWindowIndex hN i (Fin.last N) (j.val+1) hj').trans (by congr 1)
        simp only [f,crossoverBackwardWindowWeights,hRev,Nat.sub_sub_self hj,hIdx,smul_smul]
      change F ((∑ j,f j), b • z (ginibreCyclicWindowIndex hN i (Fin.last N))+a • ∑ j,f j)=g (e i)
      rw [hFront,hEnd]
      unfold g
      congr 1
      rw [show S (N+1) (e i)=z (e i)+a • S N (p (e i)) from ginibreCyclicGeometricSum_succ_shift p a N z _,
        smul_add,smul_comm a b]
    _ = _ := Equiv.sum_comp e g

end NHBandPoisson
