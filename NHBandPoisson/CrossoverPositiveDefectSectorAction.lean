module

public import NHBandPoisson.CrossoverPositiveDefectGaussian

/-! A prescribed defect set retains the exact action on unaffected
edges and pays an independent one-site penalty at each deleted site. -/

@[expose] public noncomputable section

open Matrix WithLp

namespace NHBandPoisson

variable {k n : ℕ}
local notation "J" => Fin n
local notation "K" => GinibreHermitianComponent (k+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "V" => EuclideanSpace ℝ (J × K)

def crossoverPositiveDefectCoordinates (D : Finset J) (x : J → X) : J × K → ℝ :=
  fun p ↦ if p.1 ∈ D then 0 else ginibreHermitianTangentComponent (x p.1) p.2

def crossoverPositiveRegularEdges (D : Finset J) : Finset J :=
  Finset.univ.filter fun i ↦ (finRotate n).symm i ∉ D ∧ i ∉ D

def crossoverPositiveDefectCutAction (D : Finset J) (q δ : ℝ) (x : J → X) (i : J) : ℝ :=
  let j := (finRotate n).symm i
  if j ∈ D ∨ i ∈ D then
    (δ/4)*(frameMassPairJensenGap (crossoverFrameLeftGram (x i))+
      frameMassPairJensenGap (crossoverFrameLeftGram (x j)))
  else crossoverPositivePairAction q (x i) (x j)

set_option maxHeartbeats 4900000 in
theorem crossoverPositiveDefectSectorAction_le_cutAction (x : J → X)
    (D : Finset J) (d : J → ℝ) {q δ c ε : ℝ}
    (hChart : ∀ i ∉ D, ∀ p : K, |ginibreHermitianTangentComponent (x i) p| ≤ ε)
    (hGood : ∀ i ∉ D, (c/2)*(∑ p : K, (ginibreHermitianTangentComponent (x i) p)^2) ≤
      (δ/4)*frameMassPairJensenGap (crossoverFrameLeftGram (x i)))
    (hBad : ∀ i ∈ D, d i ≤ (δ/4)*frameMassPairJensenGap (crossoverFrameLeftGram (x i))) :
    let e := finRotate n
    let b := crossoverPositiveDefectCoordinates D x
    let A := crossoverPositiveDefectPrecision k q c D
    let I := crossoverPositiveRegularEdges D
    let F := ginibreAdjacentSumOn I e (crossoverPositivePairCoordinateRemainder (k := k) q ∘
      ginibreEuclideanClip ε)
    (b ⬝ᵥ A *ᵥ b) + F (toLp 2 b) + 2*∑ i ∈ D, d i ≤
      ∑ i, crossoverPositiveDefectCutAction D q δ x i := by
  intro e b A I F
  let j (i : J) := e.symm i
  let u (i : J) (p : K) := ginibreHermitianTangentComponent (x i) p
  let g (i : J) := if i ∈ D then d i else 0
  let H (i : J) := (δ/4)*frameMassPairJensenGap (crossoverFrameLeftGram (x i))
  let z (i : J) := ginibreAdjacentCoordinateMap e i (toLp 2 b)
  let Q (i : J) := ∑ p : K, (fun t ↦ b (t,p)) ⬝ᵥ
    (crossoverDefectEdgePrecision q c D i) *ᵥ (fun t ↦ b (t,p))
  let N (i : J) := if i ∈ I then crossoverPositivePairCoordinateRemainder q
    (ginibreEuclideanClip ε (z i)) else 0
  have hMemI (i : J) : i ∈ I ↔ j i ∉ D ∧ i ∉ D := by
    change i ∈ Finset.univ.filter (fun t ↦ j t ∉ D ∧ t ∉ D) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have hQ : (b ⬝ᵥ A *ᵥ b) = ∑ i, Q i := by
    rw [crossoverPositiveDefectPrecision_form]
    simp only [crossoverDefectPrecision,sum_mulVec,dotProduct_sum,Q]
    exact Finset.sum_comm
  have hF : F (toLp 2 b) = ∑ i, N i := by
    change (∑ i ∈ Finset.univ.filter (fun i ↦ j i ∉ D ∧ i ∉ D),
      crossoverPositivePairCoordinateRemainder q (ginibreEuclideanClip ε (z i))) = _
    rw [Finset.sum_filter]
    simp only [N,hMemI]
  have hG : (∑ i, (g i + g (j i))) = 2 * ∑ i ∈ D, d i := by
    rw [Finset.sum_add_distrib,Equiv.sum_comp e.symm g,← two_mul]
    congr 1
    simpa only [g,Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] using
      (Finset.sum_filter (s := (Finset.univ : Finset J)) (p := fun i ↦ i ∈ D) (f := d)).symm
  have hEdge (i : J) : Q i + N i + (g i + g (j i)) ≤
      crossoverPositiveDefectCutAction D q δ x i := by
    have hj (p : K) : z i (1,p)=b (j i,p) := by
      simp [z,j,ginibreAdjacentCoordinateMap,gaussianCoordinateMap_apply,ginibreAdjacentCoordinateIndex]
    have hi (p : K) : z i (0,p)=b (i,p) := by
      simp [z,ginibreAdjacentCoordinateMap,gaussianCoordinateMap_apply,ginibreAdjacentCoordinateIndex]
    by_cases hD : j i ∈ D ∨ i ∈ D
    · have hNot : i ∉ I := fun h ↦ hD.elim ((hMemI i).mp h).1 ((hMemI i).mp h).2
      have hSite (t : J) :
          (∑ p : K, (if t ∈ D then 1/2 else c/2 : ℝ)*(b (t,p))^2) + g t ≤ H t := by
        by_cases ht : t ∈ D
        · simpa [b,crossoverPositiveDefectCoordinates,g,ht,H] using hBad t ht
        · simpa only [b,crossoverPositiveDefectCoordinates,g,ht,ite_false,add_zero,
            ← Finset.mul_sum] using hGood t ht
      have hQt : Q i =
          (∑ p : K, (if j i ∈ D then 1/2 else c/2 : ℝ)*(b (j i,p))^2) +
            (∑ p : K, (if i ∈ D then 1/2 else c/2 : ℝ)*(b (i,p))^2) := by
        unfold Q
        simp only [crossoverDefectEdgePrecision,← show j i = (finRotate n).symm i from rfl,
          hD,ite_true,crossoverPairPrecision_form,mul_zero,zero_mul,add_zero,Finset.sum_add_distrib]
      rw [hQt,show N i = 0 by simp [N,hNot],add_zero]
      have hh := add_le_add (hSite (j i)) (hSite i)
      have hL : H (j i)+H i = crossoverPositiveDefectCutAction D q δ x i := by
        simp only [H,crossoverPositiveDefectCutAction,← show j i = (finRotate n).symm i from rfl,
          hD,ite_true,← mul_add,add_comm]
      exact (show _ ≤ H (j i)+H i by linarith only [hh]).trans_eq hL
    · have hPrev : j i ∉ D := fun h ↦ hD (Or.inl h)
      have hThis : i ∉ D := fun h ↦ hD (Or.inr h)
      have hMem : i ∈ I := (hMemI i).mpr ⟨hPrev,hThis⟩
      have hB₀ (p : K) : b (i,p)=u i p := by simp [b,crossoverPositiveDefectCoordinates,u,hThis]
      have hB₁ (p : K) : b (j i,p)=u (j i) p := by simp [b,crossoverPositiveDefectCoordinates,u,hPrev]
      have hClip : ginibreEuclideanClip ε (z i)=z i := by
        apply ginibreEuclideanClip_eq
        intro p
        obtain ⟨l,p⟩ := p
        fin_cases l
        · change |z i (0,p)| ≤ ε
          rw [hi,hB₀]
          exact hChart i hThis p
        · change |z i (1,p)| ≤ ε
          rw [hj,hB₁]
          exact hChart (j i) hPrev p
      have hR : crossoverPositivePairCoordinateRemainder q (z i) =
          crossoverPositivePairSymmetricRemainder q (x i,x (j i)) := by
        unfold crossoverPositivePairCoordinateRemainder z
        rw [ginibreFramePairComponentMap_adjacent]
        change crossoverPositivePairSymmetricRemainder q
          (ginibreHermitianTangentOfComponents (fun p ↦ b (i,p)),
            ginibreHermitianTangentOfComponents (fun p ↦ b (j i,p))) = _
        simp only [hB₀,hB₁,u,ginibreHermitianTangentOfComponents_component]
      have hQt : Q i = ∑ p : K, crossoverScalarActionQuadratic q (u (j i) p) (u i p) := by
        unfold Q
        simp only [crossoverDefectEdgePrecision,← show j i = (finRotate n).symm i from rfl,
          hD,ite_false,crossoverPairPrecision_form,hB₀,hB₁]
        apply Finset.sum_congr rfl
        intro p _
        unfold crossoverScalarActionQuadratic
        ring
      simp only [g,hPrev,hThis,ite_false,add_zero,N,hMem,ite_true,hClip,hR,hQt,
        crossoverPositiveDefectCutAction,← show j i = (finRotate n).symm i from rfl]
      exact (crossoverPositivePairAction_eq_quadratic_add_remainder q (x i) (x (j i))).ge
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset J)) fun i _ ↦ hEdge i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hG,← hF,← hQ] at h
  exact h

theorem crossoverPositiveDefectSectorAction_le (x : J → X)
    (D : Finset J) (d : J → ℝ) {q δ c ε : ℝ} (hq : 0 ≤ q)
    (hδ : 0 ≤ δ) (hBulk : q ≤ 1-δ)
    (hChart : ∀ i ∉ D, ∀ p : K, |ginibreHermitianTangentComponent (x i) p| ≤ ε)
    (hGood : ∀ i ∉ D, (c/2)*(∑ p : K, (ginibreHermitianTangentComponent (x i) p)^2) ≤
      (δ/4)*frameMassPairJensenGap (crossoverFrameLeftGram (x i)))
    (hBad : ∀ i ∈ D, d i ≤ (δ/4)*frameMassPairJensenGap (crossoverFrameLeftGram (x i))) :
    let e := finRotate n
    let b := crossoverPositiveDefectCoordinates D x
    let A := crossoverPositiveDefectPrecision k q c D
    let I := crossoverPositiveRegularEdges D
    let F := ginibreAdjacentSumOn I e (crossoverPositivePairCoordinateRemainder (k := k) q ∘
      ginibreEuclideanClip ε)
    (b ⬝ᵥ A *ᵥ b) + F (toLp 2 b) + 2*∑ i ∈ D, d i ≤
      ∑ i, crossoverPositivePairAction q (x i) (x (e.symm i)) := by
  intro e b A I F
  refine (crossoverPositiveDefectSectorAction_le_cutAction x D d hChart hGood hBad).trans ?_
  apply Finset.sum_le_sum
  intro i _
  unfold crossoverPositiveDefectCutAction
  dsimp only
  split_ifs
  · exact crossoverPositivePairAction_lower_siteGaps (x i) (x (e.symm i)) hq hδ hBulk
  · exact le_rfl

end NHBandPoisson
