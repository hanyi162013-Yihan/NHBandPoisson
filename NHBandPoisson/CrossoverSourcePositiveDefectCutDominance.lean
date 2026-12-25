module

public import NHBandPoisson.CrossoverSourcePositiveDefectActionReadout
public import NHBandPoisson.CrossoverPositiveDefectSectorAction

/-! Deleting a collar containing the unretained edges leaves the usual
Gaussian sector action and a per-site Jensen reserve on the deleted set. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))
local notation "G" => frameMassGram
local notation "g" => frameMassIncrement

theorem quarter_crossoverSourcePositiveDefectSiteCosts_le_physicalLocalGap
    {k l : ℕ} (u : U[k+1,l]) (i : Fin (l+1)) :
    let f := ginibreFrameClosedTangentField u
    let e := finRotate (l+1)
    (crossoverPositiveDefectSiteCost (f i)+crossoverPositiveDefectSiteCost (f (e.symm i)))/4 ≤
      crossoverSourcePositiveLocalGap e (crossoverSourcePositivePhysicalUnits u) i := by
  intro f e
  let j := e.symm i
  let H := crossoverSourcePositivePhysicalUnits u
  let A := G (g e H j)⁻¹
  let B := G (g e H i)
  have hInc (j : Fin (l+1)) : (g e H j:M[k+1])=ginibreFrameTriangular (f j) :=
    crossoverSourcePositivePhysicalUnits_increment u j
  have hA : A = crossoverFrameInverseRightGram (f j) := by
    unfold A frameMassGram crossoverFrameInverseRightGram
    rw [Matrix.coe_units_inv,hInc,Matrix.mul_inv_rev,Matrix.conjTranspose_nonsing_inv]
  have hB : B = crossoverFrameLeftGram (f i) := by
    unfold B frameMassGram crossoverFrameLeftGram
    rw [hInc]
  have hP := frameMassLocalJensenGap_lower_pairGaps A B (frameMassGram_posDef _) (frameMassGram_posDef _)
  change (frameMassPairJensenGap A+frameMassPairJensenGap B)/2 ≤ crossoverSourcePositiveLocalGap e H i at hP
  have hF := frameMassPairJensenGap_leftGram_le_twice_inverseRight (f j)
  rw [← hA] at hF
  have hn := crossoverPositiveDefectSiteCost_nonneg (f i)
  change 0≤frameMassPairJensenGap (crossoverFrameLeftGram (f i)) at hn
  rw [← hB] at hn
  unfold crossoverPositiveDefectSiteCost
  change (frameMassPairJensenGap (crossoverFrameLeftGram (f i))+
    frameMassPairJensenGap (crossoverFrameLeftGram (f j)))/4 ≤ _
  rw [← hB]
  linarith only [hP,hF,hn]

set_option maxHeartbeats 8500000 in
theorem crossoverSourcePositive_cutAction_with_reserve_le {k l : ℕ} (u : U[k+1,l])
    (E : Finset (Fin (l+1))) (w : Fin (l+1)→ℝ) {q δ : ℝ} (hq : 0≤q) (hδ : 0≤δ)
    (hBulk : q≤1-δ) (hCover : ∀ i ∉ E, w i=1) :
    let e := finRotate (l+1)
    let f := ginibreFrameClosedTangentField u
    let J₀ := crossoverSourcePositiveLocalGap e (crossoverSourcePositivePhysicalUnits u)
    (∑ i, crossoverPositiveDefectCutAction E q (δ/16) f i)+
      (δ/32)*(∑ i ∈ E, crossoverPositiveDefectSiteCost (f i)) ≤
      ∑ i, (if w i=1 then crossoverPositivePairAction q (f i) (f (e.symm i)) else (δ/8)*J₀ i) := by
  intro e f J₀
  let P (i : Fin (l+1)) := crossoverPositiveDefectSiteCost (f i)
  let Z (i : Fin (l+1)) := if i∈E then P i else 0
  let ψ (i : Fin (l+1)) := crossoverPositivePairAction q (f i) (f (e.symm i))
  let X (i : Fin (l+1)) := crossoverPositiveDefectCutAction E q (δ/16) f i
  have hP (i : Fin (l+1)) : 0≤P i := crossoverPositiveDefectSiteCost_nonneg _
  have hZ (i : Fin (l+1)) : Z i≤P i := by unfold Z; split_ifs; exacts [le_rfl,hP i]
  have hPoint (i : Fin (l+1)) : X i+(δ/64)*(Z i+Z (e.symm i)) ≤
      if w i=1 then ψ i else (δ/8)*J₀ i := by
    by_cases hDef : e.symm i∈E ∨ i∈E
    · have hA : (δ/8)*J₀ i≤ψ i := by
        have h := crossoverSourcePositiveScalarLocalAction_lower_gap e (crossoverSourcePositivePhysicalUnits u) hq i
        rw [crossoverSourcePositiveScalarLocalAction_eq_pairAction] at h
        exact (mul_le_mul_of_nonneg_right (by linarith only [hBulk,hδ])
          (crossoverSourcePositiveLocalGap_nonneg e _ i)).trans h
      have hJ := mul_le_mul_of_nonneg_left
        (quarter_crossoverSourcePositiveDefectSiteCosts_le_physicalLocalGap u i) (by positivity : 0≤δ/8)
      have hX : X i=(δ/64)*(P i+P (e.symm i)) := by
        unfold X crossoverPositiveDefectCutAction
        change (if e.symm i∈E ∨ i∈E then ((δ/16)/4)*(P i+P (e.symm i)) else ψ i)=_
        rw [ite_eq_left hDef]
        ring
      have hPrice := mul_le_mul_of_nonneg_left (add_le_add (hZ i) (hZ (e.symm i))) (by positivity : 0≤δ/64)
      have hLower : X i+(δ/64)*(Z i+Z (e.symm i)) ≤ (δ/8)*J₀ i := by
        change (δ/8)*((P i+P (e.symm i))/4)≤(δ/8)*J₀ i at hJ
        rw [hX]
        linarith only [hJ,hPrice]
      split_ifs with h
      · exact hLower.trans hA
      · exact hLower
    · have hi : i∉E := fun h ↦ hDef (.inr h)
      have hj : e.symm i∉E := fun h ↦ hDef (.inl h)
      change (if e.symm i∈E ∨ i∈E then ((δ/16)/4)*(P i+P (e.symm i)) else ψ i)+
        (δ/64)*(Z i+Z (e.symm i)) ≤ if w i=1 then ψ i else (δ/8)*J₀ i
      simp only [ite_false,hCover i hi,ite_true,Z,hi,hj,or_false,add_zero,mul_zero,le_refl]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (l+1)))) (fun i _ ↦ hPoint i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp e.symm Z] at h
  have hS : (∑ i, Z i)=∑ i ∈ E, P i := by
    unfold Z
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [hS] at h
  exact (show _ ≤ _ from le_of_eq (by unfold X P; ring)).trans h

end NHBandPoisson
