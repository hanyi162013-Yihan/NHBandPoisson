module

public import NHBandPoisson.CrossoverRankOneMixedAngularBound
public import NHBandPoisson.CrossoverPinnedDefectSectorIntegral

/-! The pointwise rank-one bound in the variables used for the
pinned defect-sector disintegration. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

def crossoverRetainedScalarExponent {n : ℕ} (q c W B s : ℝ)
    (D : Finset (Fin n)) (F : EuclideanSpace ℝ (Fin n × Unit) → ℝ)
    (y : {i : Fin n // i ∉ D} → ℝ) : ℝ :=
  -W*(y ⬝ᵥ crossoverDefectRetainedPrecision q c D *ᵥ y) +
    (∑ i, (B*|y i|+B*(y i)^2)) +
    s*F (crossoverScalarWithUnit (crossoverDefectRetainedVector D y))

theorem lintegral_crossoverRetainedScalarExponent {n : ℕ} (q c W B s : ℝ)
    (D : Finset (Fin n)) (F : EuclideanSpace ℝ (Fin n × Unit) → ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (crossoverRetainedScalarExponent q c W B s D F y))) =
      crossoverRetainedScalarLikelihood q c W B s D F := rfl

theorem measurable_crossoverRetainedScalarExponent {n : ℕ} (q c W B s : ℝ)
    (D : Finset (Fin n)) (F : EuclideanSpace ℝ (Fin n × Unit) → ℝ) (hF : Measurable F) :
    Measurable (crossoverRetainedScalarExponent q c W B s D F) := by
  unfold crossoverRetainedScalarExponent
  apply Measurable.add
  · unfold dotProduct Matrix.mulVec
    fun_prop
  · exact measurable_const.mul (hF.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin n × Unit ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply i.1).comp (measurable_crossoverDefectRetainedVector D))))

theorem sum_crossoverCutScalarIncrements_sq {n : ℕ} (D : Finset (Fin (n+1)))
    (x : Fin (n+1) → ℝ) :
    (∑ i, (crossoverCutScalarIncrements D x i)^2) =
      ∑ i : {i : Fin (n+1) // i ∉ D}, (x i.val)^2 := by
  rw [sum_crossoverDefect_compl D]
  simp only [crossoverCutScalarIncrements,Subtype.property,ite_true,zero_pow (by decide : (2:ℕ)≠0),
    Finset.sum_const_zero,zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_right i.property]

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I₀" => (J × (Fin 1 × Fin 1))
local notation "S" => (I₀ ⊕ I₀)

def crossoverRankOneDefectDensity (D : Finset J) (n : ℕ) (a : ℂ)
    (b y : J → ℝ) (P : Matrix S (Fin 2) ℂ) (Q : Matrix (Fin 2) S ℂ) (f : ℝ) : ℝ≥0∞ :=
  let W := (n+1:ℝ)
  let q := ‖a‖^2
  ENNReal.ofReal (f*Real.exp (-W*∑ i, crossoverScalarFrameStepEnergy q
    (b ((finRotate (l+1)).symm i)) (b i))) *
    crossoverRankOneMixedAngularDensity D n a b y P Q

set_option maxHeartbeats 2300000 in
theorem exists_crossoverRankOneDefectDensity_le {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε₀ C K ρ c α : ℝ, 0<ε₀ ∧ 0<C ∧ 1≤K ∧ 0<ρ ∧ ρ<1 ∧ 0<c ∧ c≤1 ∧ 0<α ∧ ∃ N : ℕ,
      ∀ n≥N, ∀ {l : ℕ}, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ ε ≤ ε₀,
      ∀ (b y : Fin (l+1) → ℝ) (D : Finset (Fin (l+1))),
      (∑ i, b i)=0 → (∀ i ∉ D, |b i|≤ε ∧ |y i|≤ε) → (∀ i, |y i|≤Real.pi) →
      let I := Fin (l+1) × (Fin 1 × Fin 1)
      ∀ (P : Matrix (I ⊕ I) (Fin 2) ℂ) (Q : Matrix (Fin 2) (I ⊕ I) ℂ),
      Pᴴ*P=1 → Q*Qᴴ=1 → ∀ f : ℝ, f ≤ Real.exp (∑ i, |b i|) →
      let W := (n+1:ℝ)
      let q := ‖a‖^2
      let A := crossoverRegularScalarEdges D
      let F₀ := ginibreAdjacentSumOn A (finRotate (l+1)) (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
      let F₁ := ginibreAdjacentSumOn A (finRotate (l+1)) (crossoverCompactScalarRemainder q ∘ ginibreEuclideanClip ε)
      let V₀ := crossoverRetainedScalarExponent q c W C (-W) D F₀ (fun i ↦ b i.val)
      let V₁ := crossoverRetainedScalarExponent q c W C W D F₁ (fun i ↦ y i.val)
      let g (x : ℝ) := -3*(α*W)*crossoverDefectPenalty x+C*|x|
      crossoverRankOneDefectDensity D n a b y P Q f ≤ ENNReal.ofReal
        (C*K^D.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖ *
          (crossoverRadialGammaConstant n W q)^(l+1) *
          Real.exp (C*((l+1:ℕ):ℝ)*ρ^(n+1))) *
        ENNReal.ofReal (Real.exp (V₀+V₁+∑ i ∈ D, (g (b i)+g (y i)))) := by
  obtain ⟨ε₀,B,K,ρ,d,hε₀,hε₀₁,hB,hK,hρ,hρ₁,hd,N,H⟩ :=
    exists_crossoverRankOneMixedAngularDensity_le hδ hδ₁
  let α := min d (δ/400)/2
  let c := min 1 (min d (δ/400))
  let C := B+1
  have hm : 0 < min d (δ/400) := lt_min hd (by positivity)
  have hα : 0 < α := half_pos hm
  have hc : 0 < c := lt_min zero_lt_one hm
  have hmd : min d (δ/400) ≤ d := min_le_left _ _
  have hmδ : min d (δ/400) ≤ δ/400 := min_le_right _ _
  have hcm : c ≤ min d (δ/400) := min_le_right _ _
  refine ⟨ε₀,C,K,ρ,c,α,hε₀,by unfold C; positivity,hK,hρ,hρ₁,hc,min_le_left _ _,hα,N,?_⟩
  intro n hn l hl a ha ε hε b y D hb hGood hy I P Q hP hQ f hf W q A F₀ F₁ V₀ V₁ g
  let p := (finRotate (l+1)).symm
  let E₀ := ∑ i, crossoverScalarFrameStepEnergy q (b (p i)) (b i)
  let E₁ := ∑ i, crossoverRankOneMixedAngularEnergy q d D y i
  let h (x : Fin (l+1) → ℝ) := ∑ i ∈ D, crossoverDefectPenalty (x i)
  let t (x : Fin (l+1) → ℝ) := ∑ i ∈ D, |x i|
  let r (x : Fin (l+1) → ℝ) := ∑ i : {i : Fin (l+1) // i ∉ D}, |x i.val|
  let j (x : Fin (l+1) → ℝ) := ∑ i : {i : Fin (l+1) // i ∉ D}, (x i.val)^2
  let G := crossoverRadialGammaConstant n W q
  let M := K^D.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖*G^(l+1)
  let u := ((l+1:ℕ):ℝ)*ρ^(n+1)
  let X := B*(t b+j b+j y+u)-W*E₁
  have hW : 0 < W := by unfold W; positivity
  have hM : 0 ≤ M := by unfold M G crossoverRadialGammaConstant; positivity
  have hq : q ≤ 1-δ := by unfold q; linarith only [ha]
  have hε₁ := hε.trans hε₀₁
  have hGood' i hi := And.intro ((hGood i hi).1.trans hε) ((hGood i hi).2.trans hε)
  have hDens := H n hn l hl a ha b y D hb hGood' hy P Q hP hQ
  dsimp only at hDens
  rw [sum_crossoverCutScalarIncrements_sq D b,sum_crossoverCutScalarIncrements_sq D y] at hDens
  change crossoverRankOneMixedAngularDensity D n a b y P Q ≤
    ENNReal.ofReal (B*K^D.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖*
      G^(l+1)*Real.exp X) at hDens
  have hDens' : crossoverRankOneMixedAngularDensity D n a b y P Q ≤
      ENNReal.ofReal (B*M*Real.exp X) := hDens.trans_eq (by congr 1; unfold M; ring)
  have hb' := crossoverPositiveScalarDefectAction_le D b hδ.le (sq_nonneg ‖a‖) hq hε₁
    (show c/2≤δ/400 by linarith only [hcm,hmδ,hm])
    (show 3*α/2≤δ/400 by unfold α; linarith only [hmδ,hm])
    (fun i hi ↦ (hGood i hi).1)
  have hy' := crossoverCompactScalarDefectAction_le (q := q) D y hd.le hε₁
    (show c/2≤d by linarith only [hcm,hmd,hm])
    (show 3*α/2≤d by unfold α; linarith only [hmd,hm])
    (fun i hi ↦ (hGood i hi).2)
  dsimp only at hb' hy'
  rw [← crossoverDefectRetainedPrecision_form] at hb' hy'
  let b₀ (i : {i : Fin (l+1) // i ∉ D}) := b i.val
  let y₀ (i : {i : Fin (l+1) // i ∉ D}) := y i.val
  change (b₀ ⬝ᵥ crossoverDefectRetainedPrecision q c D *ᵥ b₀) +
    F₀ (crossoverScalarWithUnit (crossoverDefectRetainedVector D b₀))+3*α*h b ≤ E₀ at hb'
  change (y₀ ⬝ᵥ crossoverDefectRetainedPrecision q c D *ᵥ y₀) -
    F₁ (crossoverScalarWithUnit (crossoverDefectRetainedVector D y₀))+3*α*h y ≤ E₁ at hy'
  have hAbs (x : Fin (l+1) → ℝ) : (∑ i, |x i|)=t x+r x := by
    rw [sum_crossoverDefect_compl D]
    change (∑ i : D, |x i.val|)+(∑ i : {i : Fin (l+1) // i ∉ D}, |x i.val|)=
      (∑ i ∈ D, |x i|)+r x
    rw [Finset.sum_coe_sort (s := D) (f := fun i ↦ |x i|)]
  have hV (s : ℝ) (F : EuclideanSpace ℝ (Fin (l+1) × Unit) → ℝ) (x : Fin (l+1) → ℝ) :
      let x₀ (i : {i : Fin (l+1) // i ∉ D}) := x i.val
      crossoverRetainedScalarExponent q c W C s D F x₀ =
        -W*(x₀ ⬝ᵥ crossoverDefectRetainedPrecision q c D *ᵥ x₀) +
          C*(r x+j x)+s*F (crossoverScalarWithUnit (crossoverDefectRetainedVector D x₀)) := by
    intro x₀
    simp only [crossoverRetainedScalarExponent,Finset.sum_add_distrib,← Finset.mul_sum,r,j,x₀,mul_add]
  have hg : (∑ i ∈ D, (g (b i)+g (y i))) =
      -3*(α*W)*(h b+h y)+C*(t b+t y) := by
    calc
      _ = ∑ i ∈ D, (-3*(α*W)*(crossoverDefectPenalty (b i)+crossoverDefectPenalty (y i))+
          C*(|b i|+|y i|)) := Finset.sum_congr rfl fun i _ ↦ by unfold g; ring
      _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,h,t]
  have hX : (∑ i, |b i|)-W*E₀+X ≤ C*u + (V₀+V₁+∑ i ∈ D, (g (b i)+g (y i))) := by
    rw [hAbs,hg]
    change _ ≤ C*u+(crossoverRetainedScalarExponent q c W C (-W) D F₀ b₀ +
      crossoverRetainedScalarExponent q c W C W D F₁ y₀ + _)
    rw [hV,hV]
    unfold X C
    nlinarith only [mul_le_mul_of_nonneg_left hb' hW.le,mul_le_mul_of_nonneg_left hy' hW.le,
      show 0≤u by unfold u; positivity,show 0≤j b by unfold j; positivity,
      show 0≤j y by unfold j; positivity,show 0≤r b by unfold r; positivity,
      show 0≤r y by unfold r; positivity,show 0≤t y by unfold t; positivity,
      mul_nonneg hB.le (show 0≤r b by unfold r; positivity),
      mul_nonneg hB.le (show 0≤r y by unfold r; positivity),
      mul_nonneg hB.le (show 0≤t y by unfold t; positivity)]
  unfold crossoverRankOneDefectDensity
  change ENNReal.ofReal (f*Real.exp (-W*E₀))*_ ≤ _
  refine (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hf (Real.exp_nonneg _))) hDens').trans ?_
  have hK₀ : 0≤K := zero_le_one.trans hK
  have hC₀ : 0≤C := by unfold C; positivity
  have hG : 0≤crossoverRadialGammaConstant n W q := by unfold crossoverRadialGammaConstant; positivity
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = B*M*Real.exp ((∑ i, |b i|)-W*E₀+X) := by simp only [Real.exp_add,sub_eq_add_neg]; ring
    _ ≤ C*M*Real.exp (C*u+(V₀+V₁+∑ i ∈ D, (g (b i)+g (y i)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM)
        (Real.exp_le_exp.mpr hX) (Real.exp_nonneg _) (by unfold C; positivity)
    _ = _ := by unfold M u G; rw [Real.exp_add]; ring

end NHBandPoisson
