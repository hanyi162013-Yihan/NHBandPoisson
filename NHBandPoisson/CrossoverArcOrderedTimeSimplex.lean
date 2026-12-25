module

public import NHBandPoisson.CrossoverArcTriangleFubini
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The finite chronological simplex can be sliced at either endpoint. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def crossoverArcOrderedTimeSimplex (n : ℕ) (a b : ℝ) : Set (Fin n→ℝ) :=
  {t | Monotone t ∧ ∀ i, t i∈Icc a b}

theorem measurableSet_crossoverArcOrderedTimeSimplex (n : ℕ) (a b : ℝ) :
    MeasurableSet (crossoverArcOrderedTimeSimplex n a b) := by
  have hMono : MeasurableSet {t : Fin n→ℝ | Monotone t} := by
    have h : {t : Fin n→ℝ | Monotone t} =
        ⋂ i : Fin n, ⋂ j : Fin n, {t | i≤j → t i≤t j} := by
      ext t
      simp only [mem_ofPred_eq,mem_iInter,Monotone]
    rw [h]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hs : i≤j
    · simpa only [hs,true_implies] using
        measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [hs]
  have hBound : MeasurableSet {t : Fin n→ℝ | ∀ i, t i∈Icc a b} := by
    have h : {t : Fin n→ℝ | ∀ i, t i∈Icc a b} =
        ⋂ i : Fin n, (fun t ↦ t i) ⁻¹' Icc a b := by
      ext t
      simp
    rw [h]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Icc
  exact hMono.inter hBound

theorem crossoverArcOrderedTimeSimplex_subset_cube (n : ℕ) (a b : ℝ) :
    crossoverArcOrderedTimeSimplex n a b ⊆ Icc (fun _ ↦ a) (fun _ ↦ b) := by
  intro t ht
  exact ⟨fun i ↦ (ht.2 i).1,fun i ↦ (ht.2 i).2⟩

theorem crossoverArcOrderedTimeSimplex_snoc {n : ℕ} {a b s : ℝ} (t : Fin n→ℝ) :
    Fin.snoc t s∈crossoverArcOrderedTimeSimplex (n+1) a b ↔
      s∈Icc a b ∧ t∈crossoverArcOrderedTimeSimplex n a s := by
  constructor
  · intro h
    refine ⟨by simpa using h.2 (Fin.last n),?_,?_⟩
    · intro i j hij
      simpa only [Fin.snoc_castSucc] using h.1 (Fin.castSucc_le_castSucc_iff.mpr hij)
    · intro i
      refine ⟨?_,?_⟩
      · simpa only [Fin.snoc_castSucc] using (h.2 i.castSucc).1
      · simpa only [Fin.snoc_castSucc,Fin.snoc_last] using h.1 (Fin.le_last i.castSucc)
  · rintro ⟨hs,hMono,hBound⟩
    refine ⟨?_,?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        have hj : j=Fin.last n := le_antisymm (Fin.le_last j) hij
        simp [hj]
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using (hBound i).2
        | cast j => simpa only [Fin.snoc_castSucc] using hMono (Fin.castSucc_le_castSucc_iff.mp hij)
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hs
      | cast i => simpa only [Fin.snoc_castSucc] using
          (show t i∈Icc a b from ⟨(hBound i).1,(hBound i).2.trans hs.2⟩)

theorem crossoverArcOrderedTimeSimplex_cons {n : ℕ} {a b s : ℝ} (t : Fin n→ℝ) :
    Fin.cons s t∈crossoverArcOrderedTimeSimplex (n+1) a b ↔
      s∈Icc a b ∧ t∈crossoverArcOrderedTimeSimplex n s b := by
  constructor
  · intro h
    refine ⟨by simpa using h.2 0,?_,?_⟩
    · intro i j hij
      simpa only [Fin.cons_succ] using h.1 (Fin.succ_le_succ_iff.mpr hij)
    · intro i
      refine ⟨?_,?_⟩
      · simpa only [Fin.cons_zero,Fin.cons_succ] using h.1 (Fin.zero_le i.succ)
      · simpa only [Fin.cons_succ] using (h.2 i.succ).2
  · rintro ⟨hs,hMono,hBound⟩
    refine ⟨?_,?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => simpa only [Fin.cons_zero,Fin.cons_succ] using (hBound j).1
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos i) hij).elim
        | succ j => simpa only [Fin.cons_succ] using hMono (Fin.succ_le_succ_iff.mp hij)
    · intro i
      induction i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hs
      | succ i => simpa only [Fin.cons_succ] using
          (show t i∈Icc a b from ⟨hs.1.trans (hBound i).1,(hBound i).2⟩)

end NHBandPoisson
