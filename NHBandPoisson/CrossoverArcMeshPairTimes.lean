module

public import NHBandPoisson.CrossoverArcEulerTraceWords
public import NHBandPoisson.CrossoverArcMeshQuadrature
public import Mathlib.Data.List.OfFn

/-! Descending word pairs give disjoint mesh increment intervals,
including a canonical endpoint on the unit interval. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

def crossoverArcMeshBridgeTime (n j : ℕ) : unitInterval :=
  projIcc 0 1 zero_le_one (crossoverArcMeshTime n j)

theorem coe_crossoverArcMeshBridgeTime {n j : ℕ} (hj : j≤n+1) :
    (crossoverArcMeshBridgeTime n j:ℝ)=crossoverArcMeshTime n j := by
  unfold crossoverArcMeshBridgeTime
  rw [projIcc_of_mem zero_le_one (crossoverArcMeshTime_mem n hj)]

def crossoverArcMeshBridgePairStart (n : ℕ) (p : List (ℕ×ℕ)) (i : Fin p.length) : unitInterval :=
  crossoverArcMeshBridgeTime n (p.get i).2

def crossoverArcMeshBridgePairEnd (n : ℕ) (p : List (ℕ×ℕ)) (i : Fin p.length) : unitInterval :=
  crossoverArcMeshBridgeTime n (p.get i).1

theorem crossoverArcMeshBridgePairTimes_separated {n : ℕ} {p : List (ℕ×ℕ)}
    (hp : p.flatMap (fun x ↦ [x.1,x.2])∈crossoverArcEulerIndexWords (n+1)) :
    let a := crossoverArcMeshBridgePairStart n p
    let b := crossoverArcMeshBridgePairEnd n p
    (∀ i, (a i:ℝ)≤b i) ∧
    (∀ i j, i≠j → (b i:ℝ)≤a j ∨ (b j:ℝ)≤a i) := by
  intro a b
  obtain ⟨hPair,hSep⟩ := crossoverArcEulerWord_pairs_descending
    (crossoverArcEulerIndexWords_descending hp).1
  have hMem (i : Fin p.length) := crossoverArcEulerWord_pairs_indices_lt hp _ (List.get_mem p i)
  have ha (i : Fin p.length) : (a i:ℝ)=crossoverArcMeshTime n (p.get i).2 :=
    coe_crossoverArcMeshBridgeTime (hMem i).2.le
  have hb (i : Fin p.length) : (b i:ℝ)=crossoverArcMeshTime n (p.get i).1 :=
    coe_crossoverArcMeshBridgeTime (hMem i).1.le
  have hCross {i j : Fin p.length} (hij : i<j) : (b j:ℝ)≤a i := by
    rw [ha,hb]
    exact monotone_crossoverArcMeshTime n (hSep.rel_get_of_lt hij).le
  refine ⟨fun i ↦ ?_,fun i j hij ↦ ?_⟩
  · rw [ha,hb]
    exact monotone_crossoverArcMeshTime n (hPair _ (List.get_mem p i)).le
  · exact (lt_or_gt_of_ne hij).elim (fun h ↦ Or.inr (hCross h)) (fun h ↦ Or.inl (hCross h))

end NHBandPoisson
