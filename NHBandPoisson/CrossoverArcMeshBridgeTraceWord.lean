module

public import NHBandPoisson.CrossoverArcMeshPairTimes
public import NHBandPoisson.CrossoverArcPairedBridgeProduct
public import NHBandPoisson.CrossoverArcCutMarkIntegral

/-! Even finite bridge trace words are exactly the two marked products
of the disjoint mesh increments. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcEulerBridgeTraceWord (r s δ : ℂ) (d : ℝ) (n : ℕ) (m : ℤ)
    (f : P×P) (w : List ℕ) : ℂ :=
  let q (t : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f t)
  let p (t : ℝ) := crossoverArcIntervalMark d t*Complex.exp (-crossoverArcBridgePhaseOnLine m f t)
  crossoverArcEulerTraceWord r s δ (p ∘ crossoverArcMeshTime n) (q ∘ crossoverArcMeshTime n) w

private theorem list_prod_map_eq_prod_get {α β : Type*} [CommMonoid β] (l : List α) (F : α→β) :
    (l.map F).prod=∏ i : Fin l.length,F (l.get i) := by
  rw [← List.ofFn_getElem_eq_map,List.prod_ofFn]
  rfl

theorem crossoverArcEulerBridgeTraceWord_pairs (r s δ : ℂ) (d : ℝ) (n : ℕ) (m : ℤ)
    (f : P×P) (w : List (ℕ×ℕ)) (hw : w.flatMap (fun x ↦ [x.1,x.2])∈crossoverArcEulerIndexWords (n+1)) :
    let a := crossoverArcMeshBridgePairStart n w
    let b := crossoverArcMeshBridgePairEnd n w
    let h (u : unitInterval) := crossoverArcIntervalMark d u
    crossoverArcEulerBridgeTraceWord r s δ d n m f (w.flatMap (fun x ↦ [x.1,x.2])) =
      δ^(2*w.length)*(r*s)^w.length*
        (crossoverArcPairedBridgeProduct a b h m f+crossoverArcPairedBridgeProduct b a h m f) := by
  intro a b h
  let Q (j : ℕ) := Complex.exp (crossoverArcBridgePhase m f (crossoverArcMeshBridgeTime n j))
  let A (j : ℕ) := crossoverArcIntervalMark d (crossoverArcMeshTime n j)*
    Complex.exp (-crossoverArcBridgePhase m f (crossoverArcMeshBridgeTime n j))
  have hA (j : ℕ) (hj : j≤n+1) : A j=h (crossoverArcMeshBridgeTime n j)*
      Complex.exp (-crossoverArcBridgePhase m f (crossoverArcMeshBridgeTime n j)) := by
    change A j=crossoverArcIntervalMark d (crossoverArcMeshBridgeTime n j)*
      Complex.exp (-crossoverArcBridgePhase m f (crossoverArcMeshBridgeTime n j))
    rw [coe_crossoverArcMeshBridgeTime hj]
  have hInd (i : Fin w.length) :=
    crossoverArcEulerWord_pairs_indices_lt hw _ (List.get_mem w i)
  change crossoverArcEulerTraceWord r s δ A Q (w.flatMap (fun x ↦ [x.1,x.2]))=_
  rw [crossoverArcEulerTraceWord_pairs,list_prod_map_eq_prod_get,list_prod_map_eq_prod_get]
  have hForward :
      (∏ i : Fin w.length,Q (w.get i).1*A (w.get i).2)=crossoverArcPairedBridgeProduct a b h m f := by
    unfold crossoverArcPairedBridgeProduct
    apply Finset.prod_congr rfl
    intro i _
    rw [hA _ (hInd i).2.le]
    change Q (w.get i).1*(h (a i)*Complex.exp (-crossoverArcBridgePhase m f (a i))) =
      h (a i)*Complex.exp (-crossoverArcBridgePhase m f (a i))*Q (w.get i).1
    exact mul_comm _ _
  have hReverse :
      (∏ i : Fin w.length,A (w.get i).1*Q (w.get i).2)=crossoverArcPairedBridgeProduct b a h m f := by
    unfold crossoverArcPairedBridgeProduct
    apply Finset.prod_congr rfl
    intro i _
    rw [hA _ (hInd i).1.le]
    rfl
  rw [hForward,hReverse]

theorem crossoverArcEulerBridgeTraceWord_single_pairs (r s δ : ℂ) (d : ℝ) (n : ℕ) (m : ℤ)
    (f : P×P) (x : ℕ) (w : List (ℕ×ℕ)) :
    crossoverArcEulerBridgeTraceWord r s δ d n m f (x::w.flatMap (fun y ↦ [y.1,y.2]))=0 :=
  crossoverArcEulerTraceWord_single_pairs r s δ _ _ x w

end NHBandPoisson
