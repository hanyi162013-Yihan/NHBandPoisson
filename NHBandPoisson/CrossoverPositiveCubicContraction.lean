module

public import NHBandPoisson.CrossoverComplexRealCrossing
public import NHBandPoisson.CrossoverPositiveCrossingEntry

/-! The positive cubic variance uses only rational oriented entry
pairings and the two-sided scalar lag sum. -/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate
open Polynomial

namespace NHBandPoisson

local notation "W" => (Fin 3→Fin 6)
local notation "U[" k "]" => (Fin 3→Fin k)
local notation "B" => (Fin 3→Fin 2)

def crossoverPositiveCubicCrossingOffset (w w' : W) (σ : Equiv.Perm (Fin 3)) : Fin 3→Fin 3 :=
  fun i ↦ crossoverAdjacentLagOffset (crossoverPositiveWordSite (w i)) (crossoverPositiveWordSite (w' (σ i)))

def crossoverPositiveCubicCrossingRational {k : ℕ} (w w' : W) (u u' : U[k])
    (σ : Equiv.Perm (Fin 3)) : ℚ :=
  let p (conjugate : Bool) := ∏ i, crossoverPositiveCrossingEntryRational conjugate
    (w i) (w' (σ i)) (u i) (u (i+1)) (u' (σ i)) (u' (σ i+1))
  (p false+p true)/2

def crossoverPositiveCubicContractedPair {k : ℕ} (r : ℝ) (w w' : W) (u u' : U[k]) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 3),
    crossoverAdjacentCubicLagFactors r (crossoverPositiveCubicCrossingOffset w w' σ)*
      (crossoverPositiveCubicCrossingRational w w' u u' σ:ℝ)

private theorem crossoverPositiveCubicWordLag_eq_site {k : ℕ} (w : W) (u : U[k]) (b : B) (i : Fin 3) :
    crossoverPositiveCubicWordLag (w,u,b) i=crossoverPositiveWordSite (w i) := rfl

set_option maxHeartbeats 4000000 in
theorem sum_crossoverPositiveCubicWordCrossing_eq_contractedPair {k : ℕ}
    (r : ℝ) (w w' : W) (u u' : U[k]) :
    let Q := (crossoverPositiveCriticalActionWordPolynomial.coeff 3).coeff
    (∑ a : B,∑ b : B,crossoverPositiveCubicWordCrossing r (w,u,a) (w',u',b))=
      (Q (crossoverPositiveWordTuple w):ℝ)*(Q (crossoverPositiveWordTuple w'):ℝ)*
        crossoverPositiveCubicContractedPair r w w' u u' := by
  intro Q
  let f (i : Fin 3) := crossoverPositiveWordEntryWeight (w i) (u i) (u (i+1))
  let g (i : Fin 3) := crossoverPositiveWordEntryWeight (w' i) (u' i) (u' (i+1))
  let p (i : Fin 3) (a : Fin 2) := (crossoverPositiveWordEntryIndex (w i) (u i) (u (i+1)) a).2
  let q (i : Fin 3) (b : Fin 2) := (crossoverPositiveWordEntryIndex (w' i) (u' i) (u' (i+1)) b).2
  let c := Q (crossoverPositiveWordTuple w)
  let d := Q (crossoverPositiveWordTuple w')
  let L (σ : Equiv.Perm (Fin 3)) :=
    crossoverAdjacentCubicLagFactors r (crossoverPositiveCubicCrossingOffset w w' σ)
  let X (σ : Equiv.Perm (Fin 3)) (a b : B) :=
    if ∀ i,p i (a i)=q (σ i) (b (σ i)) then
      ((c:ℂ)*∏ i,f i (a i)).re*((d:ℂ)*∏ i,g i (b i)).re else 0
  have hX (a b : B) : crossoverPositiveCubicWordCrossing r (w,u,a) (w',u',b)=∑ σ,L σ*X σ a b := by
    unfold crossoverPositiveCubicWordCrossing
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [crossoverPositiveCubicWordLag_eq_site]
    change (((c:ℂ)*∏ i,f i (a i)).re*((d:ℂ)*∏ i,g i (b i)).re)*
      (if ∀ i,p i (a i)=q (σ i) (b (σ i)) then L σ else 0)=L σ*X σ a b
    unfold X
    split_ifs <;> ring
  have hF (σ : Equiv.Perm (Fin 3)) : (∑ a,∑ b,X σ a b)=
      (c:ℝ)*(d:ℝ)*(crossoverPositiveCubicCrossingRational w w' u u' σ:ℝ) := by
    have h := sum_crossoverComplexRealCrossing f g p q σ (c:ℂ) (d:ℂ)
    simp only at h
    let e (c : Bool) (i : Fin 3) :=
      crossoverPositiveCrossingEntryRational c (w i) (w' (σ i)) (u i) (u (i+1)) (u' (σ i)) (u' (σ i+1))
    have hP (i : Fin 3) :
        (∑ t : Fin 2×Fin 2,if p i t.1=q (σ i) t.2 then f i t.1*g (σ i) t.2 else 0)=(e false i:ℂ) := by
      exact sum_crossoverPositiveCrossingEntry_eq_rational false (w i) (w' (σ i)) (u i) (u (i+1))
        (u' (σ i)) (u' (σ i+1))
    have hQ (i : Fin 3) :
        (∑ t : Fin 2×Fin 2,if p i t.1=q (σ i) t.2 then f i t.1*conj (g (σ i) t.2) else 0)=(e true i:ℂ) := by
      exact sum_crossoverPositiveCrossingEntry_eq_rational true (w i) (w' (σ i)) (u i) (u (i+1))
        (u' (σ i)) (u' (σ i+1))
    convert h using 1
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      unfold X
      by_cases hm : ∀ i,p i (a i)=q (σ i) (b (σ i)) <;> simp only [hm,ite_true,ite_false]
    · simp only [hP,hQ,← Complex.ofReal_ratCast,Complex.conj_ofReal,← Complex.ofReal_prod,
        ← Complex.ofReal_mul,Complex.ofReal_re,crossoverPositiveCubicCrossingRational,
        Rat.cast_div,Rat.cast_add,Rat.cast_prod]
      norm_num [e] <;> ring
  simp only [hX,crossoverPositiveCubicContractedPair,Finset.mul_sum]
  calc
    (∑ a : B,∑ b : B,∑ σ,L σ*X σ a b)=∑ σ,∑ a : B,∑ b : B,L σ*X σ a b := by
      simp_rw [Finset.sum_comm (s:=Finset.univ (α:=B)) (t:=Finset.univ (α:=Equiv.Perm (Fin 3)))]
    _ = _ := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [← Finset.mul_sum,hF]
      change L σ*((c:ℝ)*(d:ℝ)*(crossoverPositiveCubicCrossingRational w w' u u' σ:ℝ))=_
      ring

theorem crossoverPositiveCubicPairedWalkWeight_eq_contractedPairs (k : ℕ) (v r : ℝ)
    (u : Fin 3⊕Fin 3→Fin k) :
    let Q := (crossoverPositiveCriticalActionWordPolynomial.coeff 3).coeff
    crossoverPositiveCubicPairedWalkWeight k v r u=v^3*∑ w : W,∑ w' : W,
      (Q (crossoverPositiveWordTuple w):ℝ)*(Q (crossoverPositiveWordTuple w'):ℝ)*
        crossoverPositiveCubicContractedPair r w w' (u ∘ Sum.inl) (u ∘ Sum.inr) := by
  intro Q
  unfold crossoverPositiveCubicPairedWalkWeight
  simp only [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w' _ ↦ sum_crossoverPositiveCubicWordCrossing_eq_contractedPair r w w' _ _

end NHBandPoisson
