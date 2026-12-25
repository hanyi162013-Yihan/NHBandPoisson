module

public import NHBandPoisson.CrossoverRankOneDefectDensity

/-! The retained positive and angular actions can have different bulk
parameters, with one common damaged-coordinate penalty. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "p" => Equiv.symm (finRotate (l+1))

set_option maxHeartbeats 2300000 in
theorem crossoverRankOneTwoEnergyDefectAction_le
    {δ q q' c₀ W C ε : ℝ} (hδ : 0<δ) (hq : 0≤q) (hBulk : q≤1-δ)
    (hc₀ : 0<c₀) (hW : 0<W) (hC : 0≤C) (hε : ε≤1)
    (D : Finset J) (b y : J→ℝ) (hGood : ∀ i∉D, |b i|≤ε ∧ |y i|≤ε) :
    let c := min 1 (min c₀ (δ/400))
    let α := min c₀ (δ/400)/2
    let B := C+4
    let b₀ := crossoverCutScalarIncrements D b
    let y₀ := crossoverCutScalarIncrements D y
    let A := crossoverRegularScalarEdges D
    let F₀ := ginibreAdjacentSumOn A (finRotate (l+1)) (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
    let F₁ := ginibreAdjacentSumOn A (finRotate (l+1)) (crossoverCompactScalarRemainder q' ∘ ginibreEuclideanClip ε)
    let V₀ := crossoverRetainedScalarExponent q c W B (-W) D F₀ (fun i ↦ b i.val)
    let V₁ := crossoverRetainedScalarExponent q' c W B W D F₁ (fun i ↦ y i.val)
    let g (x : ℝ) := -3*(α*W)*crossoverDefectPenalty x+B*|x|
    (-W*(∑ i,crossoverScalarFrameStepEnergy q (b (p i)) (b i))) -
      W*(∑ i,crossoverRankOneMixedAngularEnergy q' c₀ D y i) +
      C*((∑ i∈D,|b i|)+(∑ i,(b₀ i)^2)+(∑ i,(y₀ i)^2))+4*(∑ i,|b i|) ≤
      V₀+V₁+∑ i∈D,(g (b i)+g (y i)) := by
  intro c α B b₀ y₀ A F₀ F₁ V₀ V₁ g
  let E₀ := ∑ i,crossoverScalarFrameStepEnergy q (b (p i)) (b i)
  let E₁ := ∑ i,crossoverRankOneMixedAngularEnergy q' c₀ D y i
  let h (x : J→ℝ) := ∑ i∈D,crossoverDefectPenalty (x i)
  let t (x : J→ℝ) := ∑ i∈D,|x i|
  let r (x : J→ℝ) := ∑ i : {i : J // i∉D},|x i.val|
  let s (x : J→ℝ) := ∑ i : {i : J // i∉D},(x i.val)^2
  have hm : 0<min c₀ (δ/400) := lt_min hc₀ (by positivity)
  have hc : c≤min c₀ (δ/400) := min_le_right _ _
  have hδC : min c₀ (δ/400)≤δ/400 := min_le_right _ _
  have hcC : min c₀ (δ/400)≤c₀ := min_le_left _ _
  have hPos := crossoverPositiveScalarDefectAction_le D b hδ.le hq hBulk hε
    (show c/2≤δ/400 by linarith only [hc,hδC,hm])
    (show 3*α/2≤δ/400 by unfold α; linarith only [hδC,hm])
    (fun i hi ↦ (hGood i hi).1)
  have hAng := crossoverCompactScalarDefectAction_le (q:=q') D y hc₀.le hε
    (show c/2≤c₀ by linarith only [hc,hcC,hm])
    (show 3*α/2≤c₀ by unfold α; linarith only [hcC,hm])
    (fun i hi ↦ (hGood i hi).2)
  dsimp only at hPos hAng
  rw [← crossoverDefectRetainedPrecision_form] at hPos hAng
  let b₁ (i : {i : J // i∉D}) := b i.val
  let y₁ (i : {i : J // i∉D}) := y i.val
  change (b₁ ⬝ᵥ crossoverDefectRetainedPrecision q c D *ᵥ b₁)+
    F₀ (crossoverScalarWithUnit (crossoverDefectRetainedVector D b₁))+3*α*h b≤E₀ at hPos
  change (y₁ ⬝ᵥ crossoverDefectRetainedPrecision q' c D *ᵥ y₁)-
    F₁ (crossoverScalarWithUnit (crossoverDefectRetainedVector D y₁))+3*α*h y≤E₁ at hAng
  have hAbs (x : J→ℝ) : (∑ i,|x i|)=t x+r x := by
    rw [sum_crossoverDefect_compl D]
    change (∑ i : D,|x i.val|)+(∑ i : {i : J // i∉D},|x i.val|)=(∑ i∈D,|x i|)+r x
    rw [Finset.sum_coe_sort (s:=D) (f:=fun i ↦ |x i|)]
  have hG : (∑ i∈D,(g (b i)+g (y i)))=-3*(α*W)*(h b+h y)+B*(t b+t y) := by
    calc
      _ = ∑ i∈D,(-3*(α*W)*(crossoverDefectPenalty (b i)+crossoverDefectPenalty (y i))+
          B*(|b i|+|y i|)) := Finset.sum_congr rfl fun i _ ↦ by unfold g; ring
      _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,h,t]
  have hV (u v : ℝ) (F : EuclideanSpace ℝ (J×Unit)→ℝ) (x : J→ℝ) :
      let x₀ (i : {i : J // i∉D}) := x i.val
      crossoverRetainedScalarExponent u c W B v D F x₀ =
        -W*(x₀ ⬝ᵥ crossoverDefectRetainedPrecision u c D *ᵥ x₀)+
          B*(r x+s x)+v*F (crossoverScalarWithUnit (crossoverDefectRetainedVector D x₀)) := by
    intro x₀
    simp only [crossoverRetainedScalarExponent,Finset.sum_add_distrib,← Finset.mul_sum,r,s,x₀,mul_add]
  rw [hAbs,hG]
  change -W*E₀-W*E₁+C*(t b+(∑ i,(b₀ i)^2)+(∑ i,(y₀ i)^2))+4*(t b+r b)≤_
  simp only [b₀,y₀,sum_crossoverCutScalarIncrements_sq]
  change -W*E₀-W*E₁+C*(t b+s b+s y)+4*(t b+r b)≤
    crossoverRetainedScalarExponent q c W B (-W) D F₀ b₁+
      crossoverRetainedScalarExponent q' c W B W D F₁ y₁+_
  rw [hV,hV]
  unfold B
  nlinarith only [mul_le_mul_of_nonneg_left hPos hW.le,mul_le_mul_of_nonneg_left hAng hW.le,
    show 0≤s b by unfold s; positivity,show 0≤s y by unfold s; positivity,
    show 0≤r y by unfold r; positivity,show 0≤t y by unfold t; positivity,
    mul_nonneg hC (show 0≤r b by unfold r; positivity),
    mul_nonneg hC (show 0≤r y by unfold r; positivity),
    mul_nonneg hC (show 0≤t y by unfold t; positivity)]

end NHBandPoisson
