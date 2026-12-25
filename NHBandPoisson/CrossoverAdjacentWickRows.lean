module

public import NHBandPoisson.CrossoverCompactWickCyclicRowCovariance

/-! Adjacent Gaussian reads on the cyclic field retain the scalar lag
covariance when their channel labels agree. -/

@[expose] public noncomputable section

open Equiv
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossoverAdjacentWickRow {L : ℕ} (w : ℕ→ℝ) (m : ℕ) (i : Fin L) (a : Fin 2) (u : I)
    (p : Fin L×I) : ℝ :=
  if p.2=u then crossoverCompactCyclicWickRows w m i a.rev p.1 else 0

omit [Fintype I] in
theorem crossoverAdjacentWickRow_eq_sum {L : ℕ} (w : ℕ→ℝ) (m : ℕ) (i : Fin L) (a : Fin 2) (u : I)
    (p : Fin L×I) :
    crossoverAdjacentWickRow w m i a u p=
      ∑ b : Fin m,if ((((finRotate L).symm^(b.val+a.val)) i),u)=p then w b else 0 := by
  have ha : 1-a.rev.val=a.val := by fin_cases a <;> decide
  rcases p with ⟨j,v⟩
  by_cases huv : v=u
  · subst v
    simp only [crossoverAdjacentWickRow,crossoverCompactCyclicWickRows,ha,Prod.mk.injEq,and_true,ite_true]
  · simp [crossoverAdjacentWickRow,huv,Ne.symm huv]

theorem sum_crossoverAdjacentWickRow_mul {L : ℕ} [NeZero L] (w : ℕ→ℝ)
    (i j : Fin L) (a b : Fin 2) (u v : I) :
    (∑ p,crossoverAdjacentWickRow w L i a u p*crossoverAdjacentWickRow w L j b v p)=
      if u=v then
        crossoverScalarFilterLagCovariance L w (j-i+Fin.ofNat L a.val-Fin.ofNat L b.val).val
      else 0 := by
  classical
  simp only [Fintype.sum_prod_type,crossoverAdjacentWickRow]
  by_cases h : u=v
  · subst v
    have hProd (p : Fin L) (v : I) :
        (if v=u then crossoverCompactCyclicWickRows w L i a.rev p else 0)*
          (if v=u then crossoverCompactCyclicWickRows w L j b.rev p else 0)=
          if v=u then crossoverCompactCyclicWickRows w L i a.rev p*
            crossoverCompactCyclicWickRows w L j b.rev p else 0 := by split_ifs <;> simp
    simp only [ite_true,hProd,Finset.sum_ite_eq',Finset.mem_univ]
    rw [sum_crossoverCompactCyclicWickRows_mul]
    have ha : 1-a.rev.val=a.val := by fin_cases a <;> decide
    have hb : 1-b.rev.val=b.val := by fin_cases b <;> decide
    simp only [ha,hb,finRotate_symm_pow_apply_sub_cast]
    congr 2
    abel
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro v₁ _
    by_cases hv : v₁=u
    · subst v₁
      simp [h]
    · simp [hv]

end NHBandPoisson
