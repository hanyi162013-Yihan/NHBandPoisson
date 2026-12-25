module

public import NHBandPoisson.CrossoverArcBridgeAlternatingCoefficient

/-! The two chronological cuts place the free exterior insertion
at opposite ends of the same ordered interior tuple. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "J[" n "]" => Fin (2*n+1)
local notation "V[" n "]" => (Fin (2*(n+1))→ℝ)

def crossoverArcInteriorMarkIndex (n : ℕ) (i : Fin (n+1)) : J[n] :=
  ⟨2*i.val,by omega⟩

theorem crossoverArcInteriorMarkIndex_last (n : ℕ) :
    crossoverArcInteriorMarkIndex n (Fin.last n)=Fin.last (2*n) := Fin.ext rfl

theorem crossoverArcInteriorMarkIndex_castSucc (n : ℕ) (i : Fin (n+1)) :
    (crossoverArcInteriorMarkIndex n i).castSucc=crossoverArcOrderedPairLeft (n+1) i :=
  Fin.ext rfl

theorem crossoverArcInteriorMarkIndex_succ (n : ℕ) (i : Fin (n+1)) :
    (crossoverArcInteriorMarkIndex n i).succ=crossoverArcOrderedPairRight (n+1) i :=
  Fin.ext rfl

def crossoverArcChronologicalCut (n : ℕ) (reverse : Bool) (d : ℝ) : Set V[n] :=
  {t | t∈crossoverArcOrderedTimeSimplex (2*(n+1)) 0 1 ∧
    ∀ i : Fin (n+1), t (if reverse then crossoverArcOrderedPairRight (n+1) i
      else crossoverArcOrderedPairLeft (n+1) i)∈Icc 0 d}

theorem measurableSet_crossoverArcChronologicalCut (n : ℕ) (reverse : Bool) (d : ℝ) :
    MeasurableSet (crossoverArcChronologicalCut n reverse d) := by
  let M : Set V[n] := {t | ∀ i : Fin (n+1), t (if reverse then
    crossoverArcOrderedPairRight (n+1) i else crossoverArcOrderedPairLeft (n+1) i)∈Icc 0 d}
  have h :
      M =
      ⋂ i : Fin (n+1), (fun t ↦ t (if reverse then crossoverArcOrderedPairRight (n+1) i
        else crossoverArcOrderedPairLeft (n+1) i)) ⁻¹' Icc 0 d := by
    ext t
    simp [M]
  have hM : MeasurableSet M := h ▸
    (MeasurableSet.iInter fun _ ↦ (measurable_pi_apply _) measurableSet_Icc)
  exact (measurableSet_crossoverArcOrderedTimeSimplex _ _ _).inter hM

theorem crossoverArcChronologicalCut_snoc (n : ℕ) (d : ℝ)
    (t : J[n]→ℝ) (y : ℝ) :
    Fin.snoc t y∈crossoverArcChronologicalCut n false d ↔
      t∈crossoverArcOrderedTimeSimplex (2*n+1) 0 d ∧ y∈Icc (t (Fin.last (2*n))) 1 := by
  have hMark (i : Fin (n+1)) :
      Fin.snoc (α:=fun _ ↦ ℝ) t y (crossoverArcOrderedPairLeft (n+1) i)=t (crossoverArcInteriorMarkIndex n i) := by
    rw [← crossoverArcInteriorMarkIndex_castSucc,Fin.snoc_castSucc]
  constructor
  · rintro ⟨hBase,hCut⟩
    obtain ⟨hy,ht⟩ := (crossoverArcOrderedTimeSimplex_snoc t).mp hBase
    have hLast : t (Fin.last (2*n))≤d := by
      have h : Fin.snoc (α:=fun _ ↦ ℝ) t y (crossoverArcOrderedPairLeft (n+1) (Fin.last n))≤d :=
        (hCut (Fin.last n)).2
      rwa [hMark,crossoverArcInteriorMarkIndex_last] at h
    exact ⟨⟨ht.1,fun i ↦ ⟨(ht.2 i).1,(ht.1 (Fin.le_last i)).trans hLast⟩⟩,
      ⟨(ht.2 (Fin.last (2*n))).2,hy.2⟩⟩
  · rintro ⟨ht,hy⟩
    refine ⟨(crossoverArcOrderedTimeSimplex_snoc t).mpr ⟨
      ⟨(ht.2 (Fin.last (2*n))).1.trans hy.1,hy.2⟩,ht.1,
      fun i ↦ ⟨(ht.2 i).1,(ht.1 (Fin.le_last i)).trans hy.1⟩⟩,?_⟩
    intro i
    change Fin.snoc (α:=fun _ ↦ ℝ) t y (crossoverArcOrderedPairLeft (n+1) i)∈Icc 0 d
    rw [hMark]
    exact ht.2 _

theorem crossoverArcChronologicalCut_cons (n : ℕ) {d : ℝ} (hd : d≤1)
    (t : J[n]→ℝ) (y : ℝ) :
    Fin.cons y t∈crossoverArcChronologicalCut n true d ↔
      t∈crossoverArcOrderedTimeSimplex (2*n+1) 0 d ∧ y∈Icc 0 (t 0) := by
  have hMark (i : Fin (n+1)) :
      Fin.cons (α:=fun _ ↦ ℝ) y t (crossoverArcOrderedPairRight (n+1) i)=t (crossoverArcInteriorMarkIndex n i) := by
    rw [← crossoverArcInteriorMarkIndex_succ,Fin.cons_succ]
  constructor
  · rintro ⟨hBase,hCut⟩
    obtain ⟨hy,ht⟩ := (crossoverArcOrderedTimeSimplex_cons t).mp hBase
    have hLast : t (Fin.last (2*n))≤d := by
      have h : Fin.cons (α:=fun _ ↦ ℝ) y t (crossoverArcOrderedPairRight (n+1) (Fin.last n))≤d :=
        (hCut (Fin.last n)).2
      rwa [hMark,crossoverArcInteriorMarkIndex_last] at h
    exact ⟨⟨ht.1,fun i ↦ ⟨hy.1.trans (ht.2 i).1,(ht.1 (Fin.le_last i)).trans hLast⟩⟩,
      ⟨hy.1,(ht.2 0).1⟩⟩
  · rintro ⟨ht,hy⟩
    refine ⟨(crossoverArcOrderedTimeSimplex_cons t).mpr ⟨
      ⟨hy.1,hy.2.trans ((ht.2 0).2.trans hd)⟩,ht.1,
      fun i ↦ ⟨hy.2.trans (ht.1 (Fin.zero_le i)),(ht.2 i).2.trans hd⟩⟩,?_⟩
    intro i
    change Fin.cons (α:=fun _ ↦ ℝ) y t (crossoverArcOrderedPairRight (n+1) i)∈Icc 0 d
    rw [hMark]
    exact ht.2 _

end NHBandPoisson
