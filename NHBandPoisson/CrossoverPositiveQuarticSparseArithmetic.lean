module

public import NHBandPoisson.CrossoverPositiveSparseWordList
public import NHBandPoisson.CrossoverPositiveQuarticArithmetic

/-! Only terms whose letters agree with all four directions of the
closed walk contribute to the quartic Wick contraction. -/

@[expose] public section

open scoped BigOperators QuadraticAlgebra

namespace NHBandPoisson

private theorem crossoverPositiveWordPairArithmetic_eq_zero_of_left
    {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (v c : R) (a b : Fin 6) (i j h l : Fin k)
    (ha : (crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape a) i j).1=0) :
    crossoverPositiveWordPairArithmetic v c a b i j h l=0 := by
  simp [crossoverPositiveWordPairArithmetic,ha]

private theorem crossoverPositiveWordPairArithmetic_eq_zero_of_right
    {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (v c : R) (a b : Fin 6) (i j h l : Fin k)
    (hb : (crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape b) h l).1=0) :
    crossoverPositiveWordPairArithmetic v c a b i j h l=0 := by
  simp [crossoverPositiveWordPairArithmetic,hb]

theorem crossoverPositiveQuarticWordArithmetic_eq_zero_of_missing_entry
    {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (v c : R) (w : Fin 4→Fin 6) (u : Fin 4→Fin k) (i : Fin 4)
    (h : (crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape (w i)) (u i) (u (i+1))).1=0) :
    crossoverPositiveQuarticWordArithmetic k v c w u=0 := by
  unfold crossoverPositiveQuarticWordArithmetic
  dsimp only
  fin_cases i
  · change (crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape (w 0)) (u 0) (u 1)).1=0 at h
    simp [crossoverPositiveWordPairArithmetic_eq_zero_of_left v c _ _ _ _ _ _ h]
  · change (crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape (w 1)) (u 1) (u 2)).1=0 at h
    simp [crossoverPositiveWordPairArithmetic_eq_zero_of_right v c _ _ _ _ _ _ h,
      crossoverPositiveWordPairArithmetic_eq_zero_of_left v c _ _ _ _ _ _ h]
  · change (crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape (w 2)) (u 2) (u 3)).1=0 at h
    simp [crossoverPositiveWordPairArithmetic_eq_zero_of_right v c _ _ _ _ _ _ h,
      crossoverPositiveWordPairArithmetic_eq_zero_of_left v c _ _ _ _ _ _ h]
  · change (crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape (w 3)) (u 3) (u 0)).1=0 at h
    simp [crossoverPositiveWordPairArithmetic_eq_zero_of_right v c _ _ _ _ _ _ h]

def crossoverPositiveQuarticWordSupported {k : ℕ} (w : Fin 4→Fin 6) (u : Fin 4→Fin k) : Bool :=
  (List.finRange 4).all fun i ↦
    decide ((crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape (w i)) (u i) (u (i+1))).1≠0)

theorem crossoverPositiveQuarticWordArithmetic_eq_zero_of_unsupported
    {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (v c : R) (w : Fin 4→Fin 6) (u : Fin 4→Fin k)
    (h : crossoverPositiveQuarticWordSupported w u=false) :
    crossoverPositiveQuarticWordArithmetic k v c w u=0 := by
  have hh : ¬∀ i : Fin 4,
      (crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape (w i)) (u i) (u (i+1))).1≠0 := by
    intro H
    rw [← Bool.not_eq_true] at h
    exact h (List.all_eq_true.mpr fun i _ ↦ decide_eq_true (H i))
  obtain ⟨i,hi⟩ := not_forall.mp hh
  exact crossoverPositiveQuarticWordArithmetic_eq_zero_of_missing_entry v c w u i (not_ne_iff.mp hi)

private theorem crossoverPositiveWordListValue_linearEvaluation {M : Type*}
    [AddCommMonoid M] [Module ℚ M] (j : ℕ) (f : (Fin j→Fin 6)→M) (L : CrossoverPositiveWordList) :
    Finsupp.linearCombination ℚ (fun w : CrossoverPositiveWord ↦
      f (crossoverPositiveReadWordList j (FreeMonoid.toList w))) (crossoverPositiveWordListValue L).coeff=
      (L.map (fun p ↦ p.1 • f (crossoverPositiveReadWordList j p.2))).sum := by
  induction L with
  | nil => simp [crossoverPositiveWordListValue]
  | cons p ps ih =>
    change Finsupp.linearCombination ℚ _
      (Finsupp.single (FreeMonoid.ofList p.2) p.1+(crossoverPositiveWordListValue ps).coeff)=_
    rw [map_add,Finsupp.linearCombination_single,ih]
    rfl

def crossoverPositiveQuarticSparseWords : CrossoverPositiveWordList :=
  crossoverPositiveWordListCompact (crossoverPositiveCriticalActionWordList 4)

def crossoverPositiveQuarticSparseListArithmetic {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (v c : R) (u : Fin 4→Fin k) : R :=
  let words := crossoverPositiveQuarticSparseWords.filter fun p ↦
    crossoverPositiveQuarticWordSupported (crossoverPositiveReadWordList 4 p.2) u
  (words.map fun p ↦ algebraMap ℚ R p.1*
    crossoverPositiveQuarticWordArithmetic k v c (crossoverPositiveReadWordList 4 p.2) u).sum

theorem crossoverPositiveQuarticSparseListArithmetic_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (v c : R) (u : Fin 4→Fin k) :
    crossoverPositiveQuarticSparseListArithmetic k v c u=crossoverPositiveQuarticListArithmetic k v c u := by
  let f (w : Fin 4→Fin 6) := crossoverPositiveQuarticWordArithmetic k v c w u
  let g (p : ℚ×List (Fin 6)) := algebraMap ℚ R p.1*f (crossoverPositiveReadWordList 4 p.2)
  let test (p : ℚ×List (Fin 6)) := crossoverPositiveQuarticWordSupported (crossoverPositiveReadWordList 4 p.2) u
  have hFilter (a : CrossoverPositiveWordList) : ((a.filter test).map g).sum=(a.map g).sum := by
    induction a with
    | nil => rfl
    | cons p ps ih =>
      cases hp : test p with
      | false =>
        have hg : g p=0 := by
          unfold g f
          rw [crossoverPositiveQuarticWordArithmetic_eq_zero_of_unsupported v c _ _ hp,mul_zero]
        simp only [List.filter_cons,hp,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,hg,zero_add,ih]
      | true =>
        simp only [List.filter_cons,hp,ite_true,List.map_cons,List.sum_cons,ih]
  have h := congrArg (fun a : MonoidAlgebra ℚ CrossoverPositiveWord ↦ Finsupp.linearCombination ℚ
    (fun w ↦ f (crossoverPositiveReadWordList 4 (FreeMonoid.toList w))) a.coeff)
    (crossoverPositiveWordListCompact_value (crossoverPositiveCriticalActionWordList 4))
  simp only [crossoverPositiveWordListValue_linearEvaluation,Algebra.smul_def] at h
  change ((crossoverPositiveQuarticSparseWords.filter test).map g).sum=_
  rw [hFilter]
  exact h

def crossoverPositiveQuarticSparseCriticalRankArithmetic (k : ℕ) : CrossoverCriticalRootAlgebra :=
  let v := algebraMap ℚ CrossoverCriticalRootAlgebra (3/2)*ω
  let c := (ω-2)*v
  ((crossoverFiniteWalkList k 4).map (crossoverPositiveQuarticSparseListArithmetic k v c)).sum

theorem crossoverPositiveQuarticSparseCriticalRankArithmetic_eq (k : ℕ) :
    crossoverPositiveQuarticSparseCriticalRankArithmetic k=crossoverPositiveQuarticCriticalRankArithmetic k := by
  unfold crossoverPositiveQuarticSparseCriticalRankArithmetic crossoverPositiveQuarticCriticalRankArithmetic
    crossoverPositiveQuarticRankArithmetic
  dsimp only
  congr 1
  apply List.map_congr_left
  intro u _
  exact crossoverPositiveQuarticSparseListArithmetic_eq _ _ _ u

end NHBandPoisson
