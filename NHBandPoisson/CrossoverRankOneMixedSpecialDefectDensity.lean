module

public import NHBandPoisson.CrossoverRankOneMixedSpecialDefectAngular
public import NHBandPoisson.CrossoverTwoEnergyDefectAction

/-! The mixed exceptional-chart density is bounded by two retained
actions and the same damaged-coordinate penalties as in the pinned law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "P" => X × Fin l

def crossoverRankOneMixedSpecialDefectDensity (D : Finset J) (k : ℕ) (a z : ℂ)
    (b y : J→ℝ) (Q : Matrix (P⊕X) P ℂ) : ℝ≥0∞ :=
  let W := (k+1:ℝ)
  let q := ‖a‖^2
  ENNReal.ofReal (Real.exp (-W*∑ i,crossoverScalarFrameStepEnergy q
    (b ((finRotate (l+1)).symm i)) (b i))) *
      crossoverRankOneMixedSpecialDefectAngularDensity D k a z b y Q

set_option maxHeartbeats 2600000 in
theorem exists_crossoverRankOneMixedSpecialDefectDensity_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε d r A B C₀ C K c α : ℝ, 0<ε ∧ 0<d ∧ 0<r ∧ r<1 ∧
      0<A ∧ 0<B ∧ 0<C₀ ∧ 0<C ∧ 1≤K ∧ 0<c ∧ c≤1 ∧ 0<α ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d → ∀ ρ≤ε,
      ∀ (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (m : ℤ) (D : Finset (Fin (l+1))),
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
      (∑ i,y i)=2*Real.pi*(m:ℝ) → (∀ i∉D, |b i|≤ρ ∧ |y i|≤ρ) → (∀ i, |y i|≤Real.pi) →
      let X₀ := Fin 1 × Fin 1
      let I₀ := X₀ × Fin l
      ∀ Q : Matrix (I₀⊕X₀) I₀ ℂ,
      Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup (I₀⊕X₀) ℂ →
      let L := ((l+1:ℕ):ℝ)
      let W := (k+1:ℝ)
      let q := ‖a‖^2
      let q' := ‖z‖^2
      let S := crossoverRegularScalarEdges D
      let F₀ := ginibreAdjacentSumOn S (finRotate (l+1)) (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ρ)
      let F₁ := ginibreAdjacentSumOn S (finRotate (l+1)) (crossoverCompactScalarRemainder q' ∘ ginibreEuclideanClip ρ)
      let V₀ := crossoverRetainedScalarExponent q c W C (-W) D F₀ (fun i ↦ b i.val)
      let V₁ := crossoverRetainedScalarExponent q' c W C W D F₁ (fun i ↦ y i.val)
      let g (x : ℝ) := -3*(α*W)*crossoverDefectPenalty x+C*|x|
      crossoverRankOneMixedSpecialDefectDensity D k a z b y Q≤
        ENNReal.ofReal (A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖*(K*L)^(6*D.card)*
          (crossoverRadialGammaConstant k W q')^(l+1)*
          Real.exp (C₀*L*(|q'-q|+r^(k+1))+B*L*‖z-a‖)) *
        ENNReal.ofReal (Real.exp (V₀+V₁+∑ i∈D,(g (b i)+g (y i)))) := by
  obtain ⟨ε₀,d,r,A,B,C₀,K,c₀,hε₀,hd,hr,hr',hA,hB,hC₀,hK,hc₀,N,H⟩ :=
    exists_crossoverRankOneMixedSpecialDefectAngularDensity_le hδ hδ₁
  let ε := min ε₀ 1
  let c := min 1 (min c₀ (δ/400))
  let α := min c₀ (δ/400)/2
  let C := C₀+4
  have hα₀ : 0<min c₀ (δ/400) := lt_min hc₀ (by positivity)
  refine ⟨ε,d,r,A,B,C₀,C,K,c,α,lt_min hε₀ zero_lt_one,hd,hr,hr',hA,hB,hC₀,by unfold C; positivity,
    hK,lt_min zero_lt_one hα₀,min_le_left _ _,half_pos hα₀,N,?_⟩
  intro k hk l hl a z ha hz hGap ρ hρ x y m D b hy hGood hπ X₀ I₀ Q hQ L W q q' S F₀ F₁ V₀ V₁ g
  let b₀ := crossoverCutScalarIncrements D b
  let y₀ := crossoverCutScalarIncrements D y
  let E₀ := ∑ i,crossoverScalarFrameStepEnergy q (b ((finRotate (l+1)).symm i)) (b i)
  let E₁ := ∑ i,crossoverRankOneMixedAngularEnergy q' c₀ D y i
  let Z := V₀+V₁+∑ i∈D,(g (b i)+g (y i))
  let M := A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖*(K*L)^(6*D.card)*
    (crossoverRadialGammaConstant k W q')^(l+1)
  let Y := C₀*((∑ i∈D,|b i|)+(∑ i,(b₀ i)^2)+(∑ i,(y₀ i)^2))+4*(∑ i,|b i|)
  let U := C₀*L*(|q'-q|+r^(k+1))+B*L*‖z-a‖
  let Δ := C₀*((∑ i∈D,|b i|)+(∑ i,(b₀ i)^2)+(∑ i,(y₀ i)^2)+L*(|q'-q|+r^(k+1)))+
    4*(∑ i,|b i|)+B*L*‖z-a‖-W*E₁
  have hM : 0≤M := by unfold M crossoverRadialGammaConstant; positivity
  have hRad : crossoverRankOneMixedSpecialDefectAngularDensity D k a z b y Q≤ENNReal.ofReal (M*Real.exp Δ) :=
    H k hk l hl a z ha hz hGap x y m D hy
      (fun i hi ↦ ⟨(hGood i hi).1.trans (hρ.trans (min_le_left _ _)),
        (hGood i hi).2.trans (hρ.trans (min_le_left _ _))⟩) hπ Q hQ
  have hq : q≤1-δ := by unfold q; linarith only [ha]
  have hW : 0<W := by unfold W; positivity
  have hAct : -W*E₀-W*E₁+Y≤Z := by
    calc
      _ = -W*E₀-W*E₁+C₀*((∑ i∈D,|b i|)+(∑ i,(b₀ i)^2)+(∑ i,(y₀ i)^2))+4*(∑ i,|b i|) := by
        unfold Y
        ring
      _ ≤ Z := crossoverRankOneTwoEnergyDefectAction_le (q' := q') hδ (sq_nonneg ‖a‖) hq hc₀ hW hC₀.le
        (hρ.trans (min_le_right _ _)) D b y hGood
  have hExp : -W*E₀+Δ≤U+Z := by
    calc
      _ = U+(-W*E₀-W*E₁+Y) := by unfold Δ U Y; ring
      _ ≤ _ := add_le_add le_rfl hAct
  change ENNReal.ofReal (Real.exp (-W*E₀))*_≤
    ENNReal.ofReal (M*Real.exp U)*ENNReal.ofReal (Real.exp Z)
  refine (mul_le_mul' le_rfl hRad).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = M*Real.exp (-W*E₀+Δ) := by rw [Real.exp_add (-W*E₀) Δ]; ring
    _ ≤ M*Real.exp (U+Z) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hM
    _ = _ := by rw [Real.exp_add U Z]; unfold M; ring

end NHBandPoisson
