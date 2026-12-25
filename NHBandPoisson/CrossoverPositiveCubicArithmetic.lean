module

public import NHBandPoisson.CrossoverPositiveCubicWalkSupport
public import NHBandPoisson.CrossoverPositiveNonemptyWordProduct
public import NHBandPoisson.CrossoverCriticalLagArithmetic
public import NHBandPoisson.CrossoverPositiveCubicCrossingCache

/-! The cubic Wick variance is given by a finite quadratic-algebra
calculation with explicit lag factors and rational entry weights. -/

@[expose] public section

open scoped BigOperators QuadraticAlgebra

namespace NHBandPoisson

local notation "R" => CrossoverCriticalRootAlgebra
local notation "U[" k "]" => (Fin 3→Fin k)
local notation "W" => (Fin 3→Fin 6)
local notation "S" => (Fin 3→Fin 2)
local notation "Π₃" => Equiv.Perm (Fin 3)

def crossoverCubicPermutations : List Π₃ :=
  let a := Equiv.swap (0:Fin 3) 1
  let b := Equiv.swap (1:Fin 3) 2
  [1,a,b,a.trans b,b.trans a,(a.trans b).trans a]

theorem crossoverCubicPermutations_nodup : crossoverCubicPermutations.Nodup := by decide +kernel

theorem sum_crossoverCubicPermutations {M : Type*} [AddCommMonoid M] (f : Π₃→M) :
    (crossoverCubicPermutations.map f).sum=∑ σ,f σ := by
  rw [← List.sum_toFinset _ crossoverCubicPermutations_nodup]
  have h := List.toFinset_card_of_nodup crossoverCubicPermutations_nodup
  rw [show crossoverCubicPermutations.toFinset=(Finset.univ : Finset Π₃) from
    Finset.eq_univ_of_card _ (by rw [h,Fintype.card_perm,Fintype.card_fin]; rfl)]

def crossoverPositiveCubicCrossingArithmetic {k : ℕ} (w w' : W) (u u' : U[k]) (σ : Π₃) : R :=
  let c := crossoverPositiveCubicCrossingRational w w' u u' σ
  if c=0 then 0 else
    algebraMap ℚ R c*crossoverCriticalLagArithmetic (crossoverPositiveCubicCrossingOffset w w' σ)

theorem crossoverCriticalRootRealEvaluation_cubicCrossing {k : ℕ}
    (w w' : W) (u u' : U[k]) (σ : Π₃) :
    crossoverCriticalRootRealEvaluation (crossoverPositiveCubicCrossingArithmetic w w' u u' σ)=
      crossoverAdjacentCubicLagFactors (Real.sqrt 3-2) (crossoverPositiveCubicCrossingOffset w w' σ)*
        (crossoverPositiveCubicCrossingRational w w' u u' σ:ℝ) := by
  unfold crossoverPositiveCubicCrossingArithmetic
  dsimp only
  split_ifs with h
  · simp [h]
  · rw [map_mul,AlgHom.commutes,crossoverCriticalRootRealEvaluation_lag,mul_comm]
    rfl

def crossoverPositiveCubicPairArithmetic {k : ℕ} (w w' : W) (u u' : U[k]) : R :=
  let value := (crossoverCubicPermutations.map (crossoverPositiveCubicCrossingArithmetic w w' u u')).sum
  if value=0 then 0 else
    algebraMap ℚ R (crossoverPositiveFastWordCoefficient (List.ofFn w))*
      algebraMap ℚ R (crossoverPositiveFastWordCoefficient (List.ofFn w'))*value

theorem crossoverCriticalRootRealEvaluation_cubicPair {k : ℕ} (w w' : W) (u u' : U[k]) :
    let Q := (crossoverPositiveCriticalActionWordPolynomial.coeff 3).coeff
    crossoverCriticalRootRealEvaluation (crossoverPositiveCubicPairArithmetic w w' u u')=
      (Q (crossoverPositiveWordTuple w):ℝ)*(Q (crossoverPositiveWordTuple w'):ℝ)*
        crossoverPositiveCubicContractedPair (Real.sqrt 3-2) w w' u u' := by
  intro Q
  let V := (crossoverCubicPermutations.map (crossoverPositiveCubicCrossingArithmetic w w' u u')).sum
  have hV : crossoverCriticalRootRealEvaluation V=crossoverPositiveCubicContractedPair (Real.sqrt 3-2) w w' u u' := by
    unfold V crossoverPositiveCubicContractedPair
    rw [sum_crossoverCubicPermutations,map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ crossoverCriticalRootRealEvaluation_cubicCrossing w w' u u' σ
  rw [← hV]
  change crossoverCriticalRootRealEvaluation (if V=0 then 0 else
    algebraMap ℚ R (crossoverPositiveFastWordCoefficient (List.ofFn w))*
      algebraMap ℚ R (crossoverPositiveFastWordCoefficient (List.ofFn w'))*V)=_
  split_ifs with h
  · simp [h]
  · rw [map_mul,map_mul,AlgHom.commutes,AlgHom.commutes]
    change _=((Q (FreeMonoid.ofList (List.ofFn w)):ℚ):ℝ)*
      ((Q (FreeMonoid.ofList (List.ofFn w')):ℚ):ℝ)*_
    unfold Q
    rw [coeff_crossoverPositiveCriticalActionWordPolynomial_eq_direct,coeff_crossoverPositiveCriticalActionWordPolynomial_eq_direct]
    simp only [crossoverPositiveFastWordCoefficient_eq]
    rfl

def crossoverPositiveCubicWalkCrossings {k : ℕ} (u u' : U[k]) : List (Π₃×ℚ) :=
  (crossoverCubicPermutations.map (fun σ ↦ (σ,crossoverPositiveCubicWalkCrossingRational u u' σ))).filter
    (fun p ↦ decide (p.2≠0))

theorem sum_crossoverPositiveCubicWalkCrossings {k : ℕ} (u u' : U[k]) (a b : S) :
    ((crossoverPositiveCubicWalkCrossings u u').map (crossoverPositiveCubicWalkCrossingTerm u u' a b)).sum=
      (crossoverCubicPermutations.map (crossoverPositiveCubicCrossingArithmetic
        (crossoverPositiveWalkWord u a) (crossoverPositiveWalkWord u' b) u u')).sum := by
  let g := crossoverPositiveCubicWalkCrossingTerm u u' a b
  have hFilter (L : List (Π₃×ℚ)) :
      ((L.filter (fun p ↦ decide (p.2≠0))).map g).sum=(L.map g).sum := by
    induction L with
    | nil => rfl
    | cons p ps ih =>
      by_cases hp : p.2=0
      · have hg : g p=0 := crossoverPositiveCubicWalkCrossingTerm_zero u u' a b p hp
        simp [hp,hg]
        simpa only [decide_not] using ih
      · simp [hp]
        simpa only [decide_not] using ih
  unfold crossoverPositiveCubicWalkCrossings
  rw [hFilter,List.map_map]
  congr 1
  apply List.map_congr_left
  intro σ _
  unfold g crossoverPositiveCubicWalkCrossingTerm crossoverPositiveCubicCrossingArithmetic
  simp only [Function.comp_apply,crossoverPositiveCubicCrossingRational_eq_walk]
  split_ifs with h
  · simp [h]
  · rfl

def crossoverPositiveCubicWalkSiteCoefficients {k : ℕ} (u : U[k]) : List (S×R) :=
  (crossoverFiniteWalkList 2 3).map fun a ↦
    (a,algebraMap ℚ R (crossoverPositiveFastWordCoefficient (List.ofFn (crossoverPositiveWalkWord u a))))

def crossoverPositiveCubicWalkPairArithmetic {k : ℕ} (u u' : U[k]) : R :=
  let L := crossoverPositiveCubicWalkCrossings u u'
  if L.isEmpty then 0 else
    let A := crossoverPositiveCubicWalkSiteCoefficients u
    let B := crossoverPositiveCubicWalkSiteCoefficients u'
    (A.map fun a ↦ (B.map fun b ↦ a.2*b.2*
      (L.map (crossoverPositiveCubicWalkCrossingTerm u u' a.1 b.1)).sum).sum).sum

theorem crossoverPositiveCubicWalkPairArithmetic_eq {k : ℕ} (u u' : U[k]) :
    crossoverPositiveCubicWalkPairArithmetic u u'=
      ((crossoverFiniteWalkList 2 3).map fun a ↦ ((crossoverFiniteWalkList 2 3).map fun b ↦
        crossoverPositiveCubicPairArithmetic (crossoverPositiveWalkWord u a) (crossoverPositiveWalkWord u' b)
          u u').sum).sum := by
  let sites := crossoverFiniteWalkList 2 3
  let L := crossoverPositiveCubicWalkCrossings u u'
  let F (a b : S) := (L.map (crossoverPositiveCubicWalkCrossingTerm u u' a b)).sum
  let c (a : S) := algebraMap ℚ R (crossoverPositiveFastWordCoefficient (List.ofFn (crossoverPositiveWalkWord u a)))
  let d (b : S) := algebraMap ℚ R (crossoverPositiveFastWordCoefficient (List.ofFn (crossoverPositiveWalkWord u' b)))
  have hTerm (a b : S) : crossoverPositiveCubicPairArithmetic (crossoverPositiveWalkWord u a)
      (crossoverPositiveWalkWord u' b) u u'=c a*d b*F a b := by
    unfold crossoverPositiveCubicPairArithmetic F
    rw [← sum_crossoverPositiveCubicWalkCrossings u u' a b]
    change (if F a b=0 then 0 else c a*d b*F a b)=c a*d b*F a b
    split_ifs with h
    · simp [h]
    · rfl
  change crossoverPositiveCubicWalkPairArithmetic u u'=(sites.map fun a ↦ (sites.map fun b ↦ _).sum).sum
  simp only [hTerm]
  unfold crossoverPositiveCubicWalkPairArithmetic crossoverPositiveCubicWalkSiteCoefficients
  dsimp only
  by_cases h : L.isEmpty=true
  · have hL : L=[] := List.isEmpty_iff.mp h
    change (if L.isEmpty then 0 else _)=_
    rw [ite_eq_left h]
    have hF (a b : S) : F a b=0 := by simp [F,hL]
    have hZ (xs : List S) : (xs.map (fun _ ↦ (0:R))).sum=0 := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simpa only [List.map_cons,List.sum_cons,zero_add] using ih
    simp only [hF,mul_zero,hZ]
  · change (if L.isEmpty then 0 else _)=_
    rw [ite_eq_right h]
    simp only [List.map_map,Function.comp_apply]
    rfl

theorem crossoverCriticalRootRealEvaluation_cubicWalkPair {k : ℕ} (u : Fin 3⊕Fin 3→Fin k) :
    let v := 3*Real.sqrt 3/2
    let r := Real.sqrt 3-2
    v^3*crossoverCriticalRootRealEvaluation (crossoverPositiveCubicWalkPairArithmetic (u ∘ Sum.inl) (u ∘ Sum.inr))=
      crossoverPositiveCubicPairedWalkWeight k v r u := by
  intro v r
  rw [crossoverPositiveCubicPairedWalkWeight_eq_site_sums]
  rw [crossoverPositiveCubicWalkPairArithmetic_eq]
  rw [sum_crossoverFiniteWalkList,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_crossoverFiniteWalkList,map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ crossoverCriticalRootRealEvaluation_cubicPair _ _ _ _

def crossoverPositiveCubicCriticalRankArithmetic (k : ℕ) : R :=
  let v := algebraMap ℚ R (3/2)*ω
  let paths := crossoverFiniteWalkList k 3
  v^3*(paths.map fun u ↦ (paths.map fun u' ↦ crossoverPositiveCubicWalkPairArithmetic u u').sum).sum

theorem crossoverPositiveWickVariance_critical_eq_rankArithmetic (k : ℕ) :
    crossoverPositiveWickVariance k 0=
      crossoverCriticalRootRealEvaluation (crossoverPositiveCubicCriticalRankArithmetic (k+1)) := by
  rw [crossoverPositiveWickVariance_critical_eq_wordVariance,crossoverPositiveWordWickVariance_eq_paired_walks,
    crossoverPositiveCubicCriticalRankArithmetic]
  rw [map_mul,map_pow,map_mul,AlgHom.commutes,crossoverCriticalRootRealEvaluation_omega,
    show algebraMap ℚ ℝ (3/2)*Real.sqrt 3=3*Real.sqrt 3/2 by norm_num; ring,
    sum_crossoverFiniteWalkList,map_sum]
  let F (u : Fin 3⊕Fin 3→Fin (k+1)) := crossoverPositiveCubicPairedWalkWeight (k+1) (3*Real.sqrt 3/2) (Real.sqrt 3-2) u
  let P (u : U[k+1]×U[k+1]) := Sum.elim u.1 u.2
  let e : (U[k+1]×U[k+1]) ≃ (Fin 3⊕Fin 3→Fin (k+1)) :=
    { toFun := P
      invFun := fun u ↦ (u ∘ Sum.inl,u ∘ Sum.inr)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun i ↦ by cases i <;> rfl }
  change (∑ u,F u)=_
  rw [← Equiv.sum_comp e F,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sum_crossoverFiniteWalkList,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun u' _ ↦ (crossoverCriticalRootRealEvaluation_cubicWalkPair (P (u,u'))).symm

end NHBandPoisson
