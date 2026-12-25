module

public import NHBandPoisson.CrossoverRankOneMixedSpecialDefectRadialIntegral
public import NHBandPoisson.CrossoverSplitAngularProduct

/-! The actual mixed determinant has the split angular action at
the test energy after integrating both sets of ordinary radials. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "P" => X × Fin l

def crossoverRankOneMixedSpecialDefectAngularDensity (D : Finset J) (k : ℕ) (a z : ℂ)
    (b y : J→ℝ) (Q : Matrix (P⊕X) P ℂ) : ℝ≥0∞ :=
  let W := (k+1:ℝ)
  let q := ‖z‖^2
  let M (i : J) := crossoverRankOneRadialMoment k 0 W (q:ℂ)
    (crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i))
  ENNReal.ofReal ‖∏ i∈crossoverRegularScalarEdges D,M i‖*
    crossoverRankOneMixedSpecialDefectRadialIntegral D k a z b y Q

set_option maxHeartbeats 2800000 in
theorem exists_crossoverRankOneMixedSpecialDefectAngularDensity_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε d r A B C K c : ℝ, 0<ε ∧ 0<d ∧ 0<r ∧ r<1 ∧
      0<A ∧ 0<B ∧ 0<C ∧ 1≤K ∧ 0<c ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d →
      ∀ (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (m : ℤ) (D : Finset (Fin (l+1))),
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
      (∑ i,y i)=2*Real.pi*(m:ℝ) → (∀ i∉D, |b i|≤ε ∧ |y i|≤ε) → (∀ i, |y i|≤Real.pi) →
      let X₀ := Fin 1 × Fin 1
      let I₀ := X₀ × Fin l
      ∀ Q : Matrix (I₀⊕X₀) I₀ ℂ,
      Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup (I₀⊕X₀) ℂ →
      let L := ((l+1:ℕ):ℝ)
      let W := (k+1:ℝ)
      let q := ‖z‖^2
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let Γ := C*((∑ i∈D,|b i|)+(∑ i,(b₀ i)^2)+(∑ i,(y₀ i)^2)+
        L*(|‖z‖^2-‖a‖^2|+r^(k+1)))
      crossoverRankOneMixedSpecialDefectAngularDensity D k a z b y Q≤
        ENNReal.ofReal (A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖*(K*L)^(6*D.card)*
          (crossoverRadialGammaConstant k W q)^(l+1)*
          Real.exp (Γ+4*(∑ i,|b i|)+B*L*‖z-a‖-
            W*∑ i,crossoverRankOneMixedAngularEnergy q c D y i)) := by
  obtain ⟨ε₀,d,r₀,A,B,C₀,K₀,c,C₁,hε₀,hd,hr₀,hr₀',hA,hB,hC₀,hK₀,hc,hC₁,N₀,H₀⟩ :=
    exists_crossoverRankOneMixedSpecialDefectRadialIntegral_le hδ hδ₁
  obtain ⟨ε₁,r₁,C₂,hε₁,hr₁,hr₁',hC₂,N₁,H₁⟩ :=
    exists_crossoverRankOneSplitAngularProduct_le (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  let ε := min ε₀ ε₁
  let r := max r₀ r₁
  let K := max 1 K₀*max 1 C₁
  let C := C₀+4+C₂
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  refine ⟨ε,d,r,A,B,C,K,c,lt_min hε₀ hε₁,hd,hr₀.trans_le (le_max_left _ _),
    max_lt hr₀' hr₁',hA,hB,by unfold C; positivity,hK,hc,max N₀ N₁,?_⟩
  intro k hk l hl a z ha hz hGap x y m D b hy hGood hπ X₀ I₀ Q hQ L W q b₀ y₀ Γ
  let E := crossoverRankOneRadialDefectSites D
  let S := crossoverRegularScalarEdges D
  let p := (finRotate (l+1)).symm
  let G := crossoverRadialGammaConstant k W q
  let J₀ := (∑ i∈D,|b i|)+(∑ i,(b₀ i)^2)+(∑ i,(y₀ i)^2)
  let Δ := |‖z‖^2-‖a‖^2|
  let U := 4*(∑ i,|b i|)+B*L*‖z-a‖
  let V := W*∑ i,crossoverRankOneMixedAngularEnergy q c D y i
  let F := A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖
  let R (i : Fin (l+1)) := C₁*G*Real.exp (-c*W*((y (p i))^2+(y i)^2))
  let Q₀ := C₀*(J₀+L*(Δ+r₀^(k+1)))+U+4*(∑ i∈D,|b i|)
  let Q₁ := C₂*(L*r₁^(k+1)+(∑ i,(y₀ i)^2))-V
  let M (i : Fin (l+1)) := crossoverRankOneRadialMoment k 0 W (q:ℂ)
    (crossoverRankOneAngularFactor (y (p i)) (y i))
  have hG : 0≤G := by unfold G W crossoverRadialGammaConstant; positivity
  have hF : 0≤F := by unfold F; positivity
  have hq : q≤1-δ := by unfold q; linarith only [hz]
  have hRad := H₀ k ((le_max_left _ _).trans hk) l hl a z ha hz hGap x y m D hy
    (fun i hi ↦ ⟨(hGood i hi).1.trans (min_le_left _ _),(hGood i hi).2.trans (min_le_left _ _)⟩)
    hπ Q hQ
  have hNorm : crossoverRankOneMixedSpecialDefectRadialIntegral D k a z b y Q ≤
      ENNReal.ofReal (F*(K₀*L)^(6*D.card)*Real.exp Q₀)*(∏ i∈E,ENNReal.ofReal (R i)) := by
    change _≤ENNReal.ofReal (F*(K₀*L)^(6*D.card)*Real.exp
      (C₀*(J₀+L*(Δ+r₀^(k+1)))+4*(∑ i,|b i|)+4*(∑ i∈D,|b i|)+B*L*‖z-a‖))*
        (∏ i∈E,ENNReal.ofReal (R i)) at hRad
    rw [show C₀*(J₀+L*(Δ+r₀^(k+1)))+4*(∑ i,|b i|)+4*(∑ i∈D,|b i|)+B*L*‖z-a‖=Q₀ by
      unfold Q₀ U; ring] at hRad
    exact hRad
  have hSplit : ‖∏ i∈S,M i‖*(∏ i∈E,R i)≤C₁^E.card*G^(l+1)*Real.exp Q₁ :=
    H₁ k ((le_max_right _ _).trans hk) l (sq_nonneg ‖z‖) hq D y
      (fun i hi ↦ (hGood i hi).2.trans (min_le_right _ _)) c C₁ hC₁.le
  have hRank : E.card≤6*D.card := (card_crossoverRankOneRadialDefectSites_le D).trans (by omega)
  have hSize : (K₀*L)^(6*D.card)*C₁^E.card≤(K*L)^(6*D.card) := by
    have h₁ := pow_le_pow_left₀ (show 0≤K₀*L by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right 1 K₀) (show 0≤L by positivity)) (6*D.card)
    have h₂ := (pow_le_pow_left₀ hC₁.le (le_max_right 1 C₁) E.card).trans
      (pow_le_pow_right₀ (le_max_left 1 C₁) hRank)
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
      (by unfold K; rw [← mul_pow]; congr 1; ring)
  have hQ : Q₀+Q₁≤Γ+U-V := by
    have h₀ : r₀^(k+1)≤r^(k+1) := pow_le_pow_left₀ hr₀.le (le_max_left r₀ r₁) (k+1)
    have h₁ : r₁^(k+1)≤r^(k+1) := pow_le_pow_left₀ hr₁.le (le_max_right r₀ r₁) (k+1)
    have h₀' := mul_le_mul_of_nonneg_left h₀ (show 0≤C₀*L by positivity)
    have h₁' := mul_le_mul_of_nonneg_left h₁ (show 0≤C₂*L by positivity)
    have hJ : (∑ i∈D,|b i|)+(∑ i,(y₀ i)^2)≤J₀ := by
      unfold J₀
      linarith only [show 0≤∑ i,(b₀ i)^2 from Finset.sum_nonneg fun i _ ↦ sq_nonneg _]
    have hY : 0≤∑ i,(y₀ i)^2 := Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
    have hU : 0≤∑ i∈D,|b i| := Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
    have hJ' := mul_le_mul_of_nonneg_left hJ (show 0≤4+C₂ by positivity)
    have hRem : 0≤4*L*r^(k+1)+(4+C₂)*L*Δ := by unfold Δ r; positivity
    change _≤(C₀+4+C₂)*(J₀+L*(Δ+r^(k+1)))+U-V
    unfold Q₀ Q₁
    nlinarith only [h₀',h₁',hJ',hRem,mul_nonneg hC₂.le hU,hY]
  change ENNReal.ofReal ‖∏ i∈S,M i‖*crossoverRankOneMixedSpecialDefectRadialIntegral D k a z b y Q≤_
  refine (mul_le_mul' le_rfl hNorm).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ show 0≤R i by unfold R; positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = F*(K₀*L)^(6*D.card)*Real.exp Q₀*(‖∏ i∈S,M i‖*(∏ i∈E,R i)) := by ring
    _ ≤ F*(K₀*L)^(6*D.card)*Real.exp Q₀*(C₁^E.card*G^(l+1)*Real.exp Q₁) :=
      mul_le_mul_of_nonneg_left hSplit (by positivity)
    _ ≤ F*(K*L)^(6*D.card)*G^(l+1)*Real.exp (Γ+U-V) := by
      rw [show F*(K₀*L)^(6*D.card)*Real.exp Q₀*(C₁^E.card*G^(l+1)*Real.exp Q₁)=
        F*((K₀*L)^(6*D.card)*C₁^E.card)*G^(l+1)*Real.exp (Q₀+Q₁) by
        rw [Real.exp_add Q₀ Q₁]
        ring]
      gcongr
    _ = _ := by
      change _=F*(K*L)^(6*D.card)*G^(l+1)*
        Real.exp (Γ+4*(∑ i,|b i|)+B*L*‖z-a‖-V)
      rw [show Γ+4*(∑ i,|b i|)+B*L*‖z-a‖-V=Γ+U-V by unfold U; ring]

end NHBandPoisson
