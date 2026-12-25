module

public import NHBandPoisson.CrossoverMixedDeterminantMoments

/-! Centered random rows make the pinned cofactor moment diagonal in
the omitted row. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossoverCofactorRowMoment (j : I) (M : I→Matrix I I ℂ) (a : I→ℂ) (i : I) : Matrix I I ℂ :=
  Matrix.of fun k l ↦ if k=j then (if l=j then a i else 0) else if l=j then 0 else M i k l

private theorem prod_crossoverCofactorRowMoment_eq_sum (j : I) (M : I→Matrix I I ℂ) (a : I→ℂ)
    (σ τ : Equiv.Perm I) :
    (∏ i,crossoverCofactorRowMoment j M a i (σ i) (τ i)) =
      ∑ p,a p*(∏ i,crossoverCofactorRowMoment j M (Pi.single p 1) i (σ i) (τ i)) := by
  let i := σ.symm j
  have hi : σ i=j := σ.apply_symm_apply _
  by_cases hj : τ i=j
  · let P := ∏ r∈Finset.univ.erase i,M r (σ r) (τ r)
    have hExpanded (v : I→ℂ) :
        (∏ r,crossoverCofactorRowMoment j M v r (σ r) (τ r))=v i*P := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [show crossoverCofactorRowMoment j M v i (σ i) (τ i)=v i by
        simp [crossoverCofactorRowMoment,hi,hj]]
      congr 1
      apply Finset.prod_congr rfl
      intro r hr
      have hr' := Finset.ne_of_mem_erase hr
      have hs : σ r≠j := fun h ↦ hr' (σ.injective (h.trans hi.symm))
      have ht : τ r≠j := fun h ↦ hr' (τ.injective (h.trans hj.symm))
      simp [crossoverCofactorRowMoment,hs,ht]
    simp_rw [hExpanded]
    rw [Finset.sum_eq_single i]
    · simp
    · intro p _ hp
      rw [Pi.single_eq_of_ne hp.symm,zero_mul,mul_zero]
    · simp
  · have hNull (v : I→ℂ) :
        (∏ r,crossoverCofactorRowMoment j M v r (σ r) (τ r))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [crossoverCofactorRowMoment,hi,hj]
    simp only [hNull,mul_zero,Finset.sum_const_zero]

theorem determinantMoment_crossoverCofactorRowMoment_eq_sum
    (j : I) (M : I→Matrix I I ℂ) (a : I→ℂ) :
    determinantMoment (crossoverCofactorRowMoment j M a) =
      ∑ i,a i*determinantMoment (crossoverCofactorRowMoment j M (Pi.single i 1)) := by
  let ε (σ τ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)*conj ((Equiv.Perm.sign τ : ℤ):ℂ)
  let P (i : I) (σ τ : Equiv.Perm I) : ℂ :=
    ∏ r,crossoverCofactorRowMoment j M (Pi.single i 1) r (σ r) (τ r)
  let f (i : I) (σ τ : Equiv.Perm I) : ℂ := a i*(ε σ τ*P i σ τ)
  calc
    _ = ∑ σ : Equiv.Perm I,∑ τ : Equiv.Perm I,∑ i,f i σ τ := by
      unfold determinantMoment
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [prod_crossoverCofactorRowMoment_eq_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by unfold f ε P; ring)
    _ = ∑ σ : Equiv.Perm I,∑ i,∑ τ : Equiv.Perm I,f i σ τ :=
      Finset.sum_congr rfl (fun σ _ ↦ Finset.sum_comm)
    _ = ∑ i,∑ σ : Equiv.Perm I,∑ τ : Equiv.Perm I,f i σ τ := Finset.sum_comm
    _ = _ := by
      unfold determinantMoment f ε P
      simp only [Finset.mul_sum]

end NHBandPoisson
