module

public import NHBandPoisson.CrossoverPositiveTracePairArithmetic

/-! For a fixed walk its diagonal, ascending and descending steps
fix the shape of each letter. Only the two possible sites remain. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

def crossoverPositiveTraceDirection {k : ℕ} (i j : Fin k) : Fin 3 :=
  if i=j then 0 else if j < i then 1 else 2

def crossoverPositiveWordAtSite (d : Fin 3) (s : Fin 2) : Fin 6 :=
  if s=0 then ⟨d.val+3,by omega⟩ else ⟨d.val,by omega⟩

theorem crossoverPositiveWordShape_atSite (d : Fin 3) (s : Fin 2) :
    crossoverPositiveWordShape (crossoverPositiveWordAtSite d s)=d := by
  fin_cases d <;> fin_cases s <;> rfl

theorem crossoverPositiveWordSite_atSite (d : Fin 3) (s : Fin 2) :
    crossoverPositiveWordSite (crossoverPositiveWordAtSite d s)=s := by
  fin_cases d <;> fin_cases s <;> rfl

theorem crossoverPositiveWordAtSite_shape_site (a : Fin 6) :
    crossoverPositiveWordAtSite (crossoverPositiveWordShape a) (crossoverPositiveWordSite a)=a := by
  fin_cases a <;> rfl

theorem crossoverPositiveRationalTraceEntry_eq_zero_of_shape {k : ℕ}
    (d : Fin 3) (i j : Fin k) (h : d≠crossoverPositiveTraceDirection i j) :
    (crossoverPositiveRationalTraceEntry d i j).1=0 := by
  rcases lt_trichotomy i j with hl | he | hg
  · have hd : d≠2 := by simpa [crossoverPositiveTraceDirection,hl.ne,not_lt_of_ge hl.le] using h
    fin_cases d <;> simp_all [crossoverPositiveRationalTraceEntry,hl.ne,not_lt_of_ge hl.le]
  · subst j
    have hd : d≠0 := by simpa [crossoverPositiveTraceDirection] using h
    fin_cases d <;> simp_all [crossoverPositiveRationalTraceEntry]
  · have hd : d≠1 := by simpa [crossoverPositiveTraceDirection,hg.ne.symm,hg] using h
    fin_cases d <;> simp_all [crossoverPositiveRationalTraceEntry,hg.ne.symm,not_lt_of_ge hg.le]

def crossoverPositiveWalkWord {m k : ℕ} [NeZero m] (u : Fin m→Fin k) (s : Fin m→Fin 2) : Fin m→Fin 6 :=
  fun i ↦ crossoverPositiveWordAtSite (crossoverPositiveTraceDirection (u i) (u (i+1))) (s i)

theorem crossoverPositiveWalkWord_shape {m k : ℕ} [NeZero m] (u : Fin m→Fin k) (s : Fin m→Fin 2)
    (i : Fin m) :
    crossoverPositiveWordShape (crossoverPositiveWalkWord u s i)=crossoverPositiveTraceDirection (u i) (u (i+1)) :=
  crossoverPositiveWordShape_atSite _ _

theorem sum_crossoverPositiveWalkWord {M : Type*} [AddCommMonoid M] {m k : ℕ} [NeZero m]
    (u : Fin m→Fin k) (f : (Fin m→Fin 6)→M)
    (h : ∀ w i,crossoverPositiveWordShape (w i)≠crossoverPositiveTraceDirection (u i) (u (i+1))→f w=0) :
    (∑ w,f w)=∑ s,f (crossoverPositiveWalkWord u s) := by
  let e : (Fin m→Fin 2) ↪ (Fin m→Fin 6) := ⟨crossoverPositiveWalkWord u,by
    intro a b hab
    funext i
    simpa only [crossoverPositiveWalkWord,crossoverPositiveWordSite_atSite] using
      congrArg (fun w : Fin m→Fin 6 ↦ crossoverPositiveWordSite (w i)) hab⟩
  change (∑ w,f w)=∑ s,f (e s)
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro w _ hw
  have hBad : ¬∀ i,crossoverPositiveWordShape (w i)=crossoverPositiveTraceDirection (u i) (u (i+1)) := by
    intro he
    apply hw
    refine Finset.mem_map.mpr ⟨fun i ↦ crossoverPositiveWordSite (w i),Finset.mem_univ _,?_⟩
    funext i
    change crossoverPositiveWordAtSite (crossoverPositiveTraceDirection (u i) (u (i+1)))
      (crossoverPositiveWordSite (w i))=w i
    rw [← he i,crossoverPositiveWordAtSite_shape_site]
  obtain ⟨i,hi⟩ := not_forall.mp hBad
  exact h w i hi

end NHBandPoisson
