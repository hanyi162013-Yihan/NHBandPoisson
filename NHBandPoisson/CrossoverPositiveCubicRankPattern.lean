module

public import NHBandPoisson.CrossoverPositiveCubicWalkVariance
public import NHBandPoisson.CrossoverPositiveQuarticRankPattern

/-! Crossing pairings between the two actual cubic traces constrain
their combined vertices to the first trace. Order embeddings preserve
the contractions, giving a binomial rank formula for the variance. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

local notation "T[" k "]" => CrossoverPositiveCubicWordTerm k
local notation "U[" k "]" => (Fin 3→Fin k)
local notation "A" => (Fin 3→Fin 6)×(Fin 3→Fin 2)

def crossoverPositiveCubicWordCrossing {k : ℕ} (r : ℝ) (b b' : T[k]) : ℝ :=
  crossoverPositiveCubicWordCoefficient b*crossoverPositiveCubicWordCoefficient b'*
    (∑ e : Equiv.Perm (Fin 3),
      if ∀ i,crossoverPositiveCubicWordLabel b i=crossoverPositiveCubicWordLabel b' (e i) then
        crossoverAdjacentCubicLagFactors r (fun i ↦ crossoverAdjacentLagOffset
          (crossoverPositiveCubicWordLag b i) (crossoverPositiveCubicWordLag b' (e i))) else 0)

def crossoverPositiveCubicPairedWalkWeight (k : ℕ) (v r : ℝ) (u : Fin 3⊕Fin 3→Fin k) : ℝ :=
  v^3*∑ a : A,∑ b : A,crossoverPositiveCubicWordCrossing r
    (a.1,u ∘ Sum.inl,a.2) (b.1,u ∘ Sum.inr,b.2)

theorem crossoverPositiveWordWickVariance_eq_paired_walks (k : ℕ) (v r : ℝ) :
    crossoverPositiveWordWickVariance k v r=
      ∑ u : Fin 3⊕Fin 3→Fin k,crossoverPositiveCubicPairedWalkWeight k v r u := by
  let E : T[k] ≃ U[k]×A :=
    { toFun := fun t ↦ (t.2.1,t.1,t.2.2)
      invFun := fun p ↦ (p.2.1,p.1,p.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let J : (Fin 3⊕Fin 3→Fin k) ≃ U[k]×U[k] :=
    { toFun := fun f ↦ (f ∘ Sum.inl,f ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun f ↦ funext fun i ↦ by cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  let C := crossoverPositiveCubicWordCrossing (k:=k) r
  have h (u : U[k]) (a : A) : E.symm (u,a)=(a.1,u,a.2) := rfl
  have hF : (∑ x : T[k],∑ y : T[k],C x y)=
      ∑ a : U[k]×A,∑ b : U[k]×A,C (E.symm a) (E.symm b) := by
    apply Fintype.sum_equiv E
    intro x
    apply Fintype.sum_equiv E
    intro y
    simp only [E.symm_apply_apply]
  have hL : (∑ a : U[k]×A,∑ b : U[k]×A,C (E.symm a) (E.symm b))=
      ∑ u : U[k],∑ a : A,∑ w : U[k],∑ b : A,C (a.1,u,a.2) (b.1,w,b.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    rfl
  have hR : (∑ p : U[k]×U[k],crossoverPositiveCubicPairedWalkWeight k v r (J.symm p))=
      ∑ u : U[k],∑ w : U[k],v^3*(∑ a : A,∑ b : A,C (a.1,u,a.2) (b.1,w,b.2)) := by
    rw [Fintype.sum_prod_type]
    rfl
  change v^3*(∑ x : T[k],∑ y : T[k],C x y)=_
  rw [← Equiv.sum_comp J.symm (crossoverPositiveCubicPairedWalkWeight k v r),hF,hL,hR]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact Finset.sum_comm

private theorem crossoverPositiveCubicWordCrossing_embedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (r : ℝ) (w w' : Fin 3→Fin 6) (u u' : U[m]) (a a' : Fin 3→Fin 2) :
    crossoverPositiveCubicWordCrossing r (w,e ∘ u,a) (w',e ∘ u',a')=
      crossoverPositiveCubicWordCrossing r (w,u,a) (w',u',a') := by
  have hC (w : Fin 3→Fin 6) (u : U[m]) (a : Fin 3→Fin 2) :
      crossoverPositiveCubicWordCoefficient (w,e ∘ u,a)=crossoverPositiveCubicWordCoefficient (w,u,a) := by
    simp only [crossoverPositiveCubicWordCoefficient,Function.comp_apply,crossoverPositiveWordEntryWeight_embedding]
  have hL (w : Fin 3→Fin 6) (u : U[m]) (a : Fin 3→Fin 2) (i : Fin 3) :
      crossoverPositiveCubicWordLabel (w,e ∘ u,a) i=
        crossoverTraceComponentEmbedding e (crossoverPositiveCubicWordLabel (w,u,a) i) := by
    exact congrArg Prod.snd (crossoverPositiveWordEntryIndex_embedding e (w i) (u i) (u (i+1)) (a i))
  have hA (w : Fin 3→Fin 6) (u : U[m]) (a : Fin 3→Fin 2) (i : Fin 3) :
      crossoverPositiveCubicWordLag (w,e ∘ u,a) i=crossoverPositiveCubicWordLag (w,u,a) i := rfl
  unfold crossoverPositiveCubicWordCrossing
  simp only [hC,hL,hA]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : ∀ i,crossoverPositiveCubicWordLabel (w,u,a) i=crossoverPositiveCubicWordLabel (w',u',a') (σ i)
  · rw [ite_eq_left (fun i ↦ congrArg (crossoverTraceComponentEmbedding e) (h i)),ite_eq_left h]
  · rw [ite_eq_right (fun he ↦ h (fun i ↦ (crossoverTraceComponentEmbedding e).injective (he i))),ite_eq_right h]

theorem crossoverPositiveCubicPairedWalkWeight_embedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (v r : ℝ) (u : Fin 3⊕Fin 3→Fin m) :
    crossoverPositiveCubicPairedWalkWeight n v r (e ∘ u)=crossoverPositiveCubicPairedWalkWeight m v r u := by
  unfold crossoverPositiveCubicPairedWalkWeight
  apply congrArg (fun t : ℝ ↦ v^3*t)
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact crossoverPositiveCubicWordCrossing_embedding e r _ _ _ _ _ _

private theorem crossoverPositiveCubicWordLabel_edge {k : ℕ} (t : T[k])
    (h : crossoverPositiveCubicWordCoefficient t≠0) (i : Fin 3) :
    crossoverPositiveTraceComponentEdge (crossoverPositiveCubicWordLabel t i)=crossoverTraceEdge t.2.1 i := by
  apply crossoverPositiveTraceComponentEdge_wordEntry
  intro hw
  apply h
  unfold crossoverPositiveCubicWordCoefficient
  dsimp only
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hw,mul_zero,Complex.zero_re]

theorem crossoverPositiveCubicPairedWalkWeight_eq_zero_of_no_matching
    (k : ℕ) (v r : ℝ) (u : Fin 3⊕Fin 3→Fin k)
    (h : ¬∃ e : Equiv.Perm (Fin 3),∀ i,
      crossoverTraceEdge (u ∘ Sum.inl) i=crossoverTraceEdge (u ∘ Sum.inr) (e i)) :
    crossoverPositiveCubicPairedWalkWeight k v r u=0 := by
  unfold crossoverPositiveCubicPairedWalkWeight
  have hC (a b : A) :
      crossoverPositiveCubicWordCrossing r (a.1,u ∘ Sum.inl,a.2) (b.1,u ∘ Sum.inr,b.2)=0 := by
    let x : T[k] := (a.1,u ∘ Sum.inl,a.2)
    let y : T[k] := (b.1,u ∘ Sum.inr,b.2)
    change crossoverPositiveCubicWordCrossing r x y=0
    unfold crossoverPositiveCubicWordCrossing
    by_cases hx : crossoverPositiveCubicWordCoefficient x=0
    · simp only [hx,zero_mul]
    by_cases hy : crossoverPositiveCubicWordCoefficient y=0
    · simp only [hy,mul_zero,zero_mul]
    have hE (e : Equiv.Perm (Fin 3)) : ¬∀ i,crossoverPositiveCubicWordLabel x i=crossoverPositiveCubicWordLabel y (e i) :=
      fun he ↦ h ⟨e,fun i ↦ (crossoverPositiveCubicWordLabel_edge x hx i).symm.trans
        ((congrArg crossoverPositiveTraceComponentEdge (he i)).trans (crossoverPositiveCubicWordLabel_edge y hy (e i)))⟩
    simp only [ite_eq_right (hE _),Finset.sum_const_zero,mul_zero]
  simp only [hC,Finset.sum_const_zero,mul_zero]

theorem crossoverPositiveWickVariance_critical_eq_binomial (k : ℕ) :
    let F (n : ℕ) := crossoverPositiveCubicPairedWalkWeight n (3*Real.sqrt 3/2) (Real.sqrt 3-2)
    crossoverPositiveWickVariance k 0=
      ∑ j∈Finset.range 4,((k+1).choose j:ℝ)*crossoverOrderPatternCoefficient F j := by
  intro F
  rw [crossoverPositiveWickVariance_critical_eq_wordVariance,crossoverPositiveWordWickVariance_eq_paired_walks]
  exact sum_crossoverCubicTracePattern_binomial F
    (fun e u ↦ crossoverPositiveCubicPairedWalkWeight_embedding e _ _ u)
    (fun n u ↦ crossoverPositiveCubicPairedWalkWeight_eq_zero_of_no_matching n _ _ u) (k+1)

end NHBandPoisson
