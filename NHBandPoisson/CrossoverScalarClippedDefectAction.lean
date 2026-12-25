module

public import NHBandPoisson.CrossoverScalarDefectAction
public import NHBandPoisson.CrossoverScalarRetainedLikelihood
public import NHBandPoisson.CrossoverRankOneRegularAngularProduct

/-! The actual positive and compact actions on a defect sector
supply the two clipped remainders in the reduced Gaussian estimate. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

local notation "E" => EuclideanSpace ℝ (Fin 2 × Unit)

theorem crossoverScalarAdjacent_proj {n : ℕ} (e : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (i : Fin n) (j : Fin 2) :
    EuclideanSpace.proj (𝕜 := ℝ) (j, ())
      (ginibreAdjacentCoordinateMap e i (crossoverScalarWithUnit x)) =
        if j = 0 then x i else x (e.symm i) := by
  change (ginibreAdjacentCoordinateMap e i (crossoverScalarWithUnit x)) (j, ()) = _
  simp only [ginibreAdjacentCoordinateMap,gaussianCoordinateMap_apply,ginibreAdjacentCoordinateIndex,
    crossoverScalarWithUnit,PiLp.toLp_apply,Function.comp_apply]
  split_ifs <;> rfl

theorem crossoverScalarAdjacentClipped_eq {n : ℕ} (e : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (i : Fin n) {ε : ℝ} (hi : |x i| ≤ ε) (hp : |x (e.symm i)| ≤ ε) :
    ginibreEuclideanClip ε (ginibreAdjacentCoordinateMap e i (crossoverScalarWithUnit x)) =
      ginibreAdjacentCoordinateMap e i (crossoverScalarWithUnit x) := by
  apply ginibreEuclideanClip_eq
  intro j
  change |(ginibreAdjacentCoordinateMap e i (crossoverScalarWithUnit x)) j| ≤ ε
  simp only [ginibreAdjacentCoordinateMap,gaussianCoordinateMap_apply,ginibreAdjacentCoordinateIndex,
    crossoverScalarWithUnit,PiLp.toLp_apply,Function.comp_apply]
  split_ifs <;> assumption

theorem crossoverScalarDefectAction_clipped_le {n : ℕ} (D : Finset (Fin n)) (x : Fin n → ℝ)
    (q c a d : ℝ) {ε : ℝ} (hε : ε ≤ 1) (hc : c/2 ≤ d) (ha : 3*a/2 ≤ d)
    (hX : ∀ i ∉ D, |x i| ≤ ε) (energy : Fin n → ℝ) (rem : E → ℝ)
    (hGood : ∀ i ∈ crossoverRegularScalarEdges D,
      energy i = crossoverScalarActionQuadratic q (x ((finRotate n).symm i)) (x i) +
        rem (ginibreAdjacentCoordinateMap (finRotate n) i (crossoverScalarWithUnit x)))
    (hBad : ∀ i ∉ crossoverRegularScalarEdges D,
      d*(crossoverDefectPenalty (x ((finRotate n).symm i))+crossoverDefectPenalty (x i))≤energy i) :
    let y := crossoverDefectRetainedVector D (fun i ↦ x i.val)
    (y ⬝ᵥ crossoverDefectPrecision q c D *ᵥ y) +
      ginibreAdjacentSumOn (crossoverRegularScalarEdges D) (finRotate n)
        (rem ∘ ginibreEuclideanClip ε) (crossoverScalarWithUnit y) +
      3*a*(∑ i ∈ D, crossoverDefectPenalty (x i)) ≤ ∑ i, energy i := by
  intro y
  let I := crossoverRegularScalarEdges D
  let e := finRotate n
  have hI (i : Fin n) (hi : i ∈ I) : i ∉ D ∧ e.symm i ∉ D :=
    (Finset.mem_filter.mp hi).2.symm
  have hArray : ∀ i ∉ D, (crossoverScalarWithUnit y) (i,()) =
      (crossoverScalarWithUnit x) (i,()) := by
    intro i hi
    change y i = x i
    simp [y,crossoverDefectRetainedVector,hi]
  have hRem : ginibreAdjacentSumOn I e (rem ∘ ginibreEuclideanClip ε) (crossoverScalarWithUnit y) =
      ∑ i ∈ I, rem (ginibreAdjacentCoordinateMap e i (crossoverScalarWithUnit x)) := by
    rw [ginibreAdjacentSumOn_eq_of_crossoverRetained e D I hI _ hArray]
    unfold ginibreAdjacentSumOn
    exact Finset.sum_congr rfl (fun i hi ↦ congrArg rem
      (crossoverScalarAdjacentClipped_eq e x i (hX i (hI i hi).1) (hX _ (hI i hi).2)))
  rw [hRem]
  have hY : y = fun i ↦ if i ∈ D then 0 else x i := by
    funext i
    by_cases hi : i ∈ D <;> simp [y,crossoverDefectRetainedVector,hi]
  rw [hY]
  exact crossoverScalarDefectAction_le D x q c a d hc ha (fun i hi ↦ (hX i hi).trans hε)
    energy _ hGood hBad

theorem crossoverPositiveScalarDefectAction_le {n : ℕ} (D : Finset (Fin n)) (x : Fin n → ℝ)
    {q c a δ ε : ℝ} (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hBulk : q ≤ 1-δ)
    (hε : ε ≤ 1) (hc : c/2 ≤ δ/400) (ha : 3*a/2 ≤ δ/400)
    (hX : ∀ i ∉ D, |x i| ≤ ε) :
    let y := crossoverDefectRetainedVector D (fun i ↦ x i.val)
    (y ⬝ᵥ crossoverDefectPrecision q c D *ᵥ y) +
      ginibreAdjacentSumOn (crossoverRegularScalarEdges D) (finRotate n)
        (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε) (crossoverScalarWithUnit y) +
      3*a*(∑ i ∈ D, crossoverDefectPenalty (x i)) ≤
        ∑ i, crossoverScalarFrameStepEnergy q (x ((finRotate n).symm i)) (x i) := by
  apply crossoverScalarDefectAction_clipped_le D x q c a (δ/400) hε hc ha hX _ _
  · intro i _
    simp only [crossoverPositiveScalarRemainder,crossoverScalarAdjacent_proj,show (1:Fin 2) ≠ 0 by decide, ite_false,ite_true]
    ring
  · exact fun i _ ↦ crossoverScalarFrameStepEnergy_defectPenalty_le hδ hq hBulk _ _

def crossoverRankOneMixedAngularEnergy {n : ℕ} (q d : ℝ) (D : Finset (Fin n))
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ crossoverRegularScalarEdges D then
    crossoverRankOneRegularAngularEnergy q (x ((finRotate n).symm i)) (x i)
  else d*((x ((finRotate n).symm i))^2+(x i)^2)

theorem crossoverCompactScalarDefectAction_le {n : ℕ} (D : Finset (Fin n)) (x : Fin n → ℝ)
    {q c a d ε : ℝ} (hd : 0 ≤ d)
    (hε : ε ≤ 1) (hc : c/2 ≤ d) (ha : 3*a/2 ≤ d)
    (hX : ∀ i ∉ D, |x i| ≤ ε) :
    let y := crossoverDefectRetainedVector D (fun i ↦ x i.val)
    (y ⬝ᵥ crossoverDefectPrecision q c D *ᵥ y) -
      ginibreAdjacentSumOn (crossoverRegularScalarEdges D) (finRotate n)
        (crossoverCompactScalarRemainder q ∘ ginibreEuclideanClip ε) (crossoverScalarWithUnit y) +
      3*a*(∑ i ∈ D, crossoverDefectPenalty (x i)) ≤
        ∑ i, crossoverRankOneMixedAngularEnergy q d D x i := by
  have h := crossoverScalarDefectAction_clipped_le D x q c a d hε hc ha hX
    (crossoverRankOneMixedAngularEnergy q d D x) (fun z ↦ -crossoverCompactScalarRemainder q z) ?_ ?_
  · simpa only [ginibreAdjacentSumOn,Function.comp_apply,Finset.sum_neg_distrib,sub_eq_add_neg] using h
  · intro i hi
    simp only [crossoverRankOneMixedAngularEnergy,hi,ite_true,crossoverRankOneRegularAngularEnergy,
      crossoverCompactScalarRemainder,crossoverScalarAdjacent_proj,show (1:Fin 2) ≠ 0 by decide, ite_false,ite_true]
    ring
  · intro i hi
    rw [crossoverRankOneMixedAngularEnergy,if_neg hi]
    exact mul_le_mul_of_nonneg_left (add_le_add (min_le_left _ _) (min_le_left _ _)) hd

end NHBandPoisson
