module

public import NHBandPoisson.GinibreRingShiftedFactors

/-! Composition of two shifted block operators adds their offsets
and multiplies their local blocks. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
local notation "J" => Fin (l+1)
local notation "P" => Matrix F F ℂ

private theorem ginibreSiteEdgeLabel_eq_iff (s t : Bool) (i j : J) :
    ginibreSiteEdgeLabel s i=ginibreSiteEdgeLabel t j ↔ s=t ∧ i=j := by
  cases s <;> cases t <;> simp [ginibreSiteEdgeLabel]

set_option maxHeartbeats 5600000 in
theorem ginibreShiftedBlockPerturbation_mul (a b c d : Bool) (p q : J) (A B : J→P) :
    ginibreShiftedBlockPerturbation a b p A*ginibreShiftedBlockPerturbation c d q B=
      if b=c then ginibreShiftedBlockPerturbation a d (p+q) (fun i ↦ A i*B (i+p)) else 0 := by
  classical
  unfold ginibreShiftedBlockPerturbation
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum,← Matrix.mul_kronecker_mul]
  by_cases h : b=c
  · subst c
    rw [ite_eq_left rfl]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (i+p)]
    · rw [Matrix.single_mul_single_same,one_mul,add_assoc]
    · intro j _ hj
      rw [Matrix.single_mul_single_of_ne (1:ℂ) _ _ _ (fun h ↦ hj ((ginibreSiteEdgeLabel_eq_iff _ _ _ _).mp h).2.symm) 1,
        Matrix.zero_kronecker]
    · exact fun hi ↦ (hi (Finset.mem_univ _)).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.single_mul_single_of_ne (1:ℂ) _ _ _ (fun he ↦ h ((ginibreSiteEdgeLabel_eq_iff _ _ _ _).mp he).1) 1,
      Matrix.zero_kronecker]

end NHBandPoisson
