module

public import NHBandPoisson.CrossoverRankOneMixedDefectRadialIntegral
public import NHBandPoisson.CrossoverScalarClippedDefectAction

/-! Combining the exact regular radial moments and the absolute
unresolved radial integral gives a common gamma factor. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I₀" => (J × (Fin 1 × Fin 1))
local notation "S" => (I₀ ⊕ I₀)
local notation "prev" => Equiv.symm (finRotate (l+1))

theorem crossoverRankOneRadialDefectSites_eq_compl (D : Finset J) :
    crossoverRankOneRadialDefectSites D = (crossoverRegularScalarEdges D)ᶜ := by
  ext i
  simp only [crossoverRankOneRadialDefectSites,crossoverRegularScalarEdges,Finset.mem_compl,
    Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem card_crossoverRankOneRadialDefectSites_le (D : Finset J) :
    (crossoverRankOneRadialDefectSites D).card ≤ 2*D.card := by
  let A := D.map (finRotate (l+1)).toEmbedding
  have hA : crossoverRankOneRadialDefectSites D = A ∪ D := by
    ext i
    simp only [crossoverRankOneRadialDefectSites,A,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_union,Finset.mem_map,Equiv.toEmbedding_apply,← Equiv.eq_symm_apply]
    constructor
    · rintro (hi|hi)
      · exact Or.inl ⟨_,hi,rfl⟩
      · exact Or.inr hi
    · rintro (⟨_,hi,rfl⟩|hi)
      · exact Or.inl hi
      · exact Or.inr hi
  rw [hA,two_mul]
  exact (Finset.card_union_le A D).trans_eq (by simp [A])

def crossoverRankOneMixedAngularDensity (D : Finset J) (n : ℕ) (a : ℂ)
    (b y : J → ℝ) (P : Matrix S (Fin 2) ℂ) (Q : Matrix (Fin 2) S ℂ) : ℝ≥0∞ :=
  let W := (n+1:ℝ)
  let q := ‖a‖^2
  let M (i : J) := crossoverRankOneRadialMoment n 0 W (q:ℂ)
    (crossoverRankOneAngularFactor (y (prev i)) (y i))
  ENNReal.ofReal ‖∏ i ∈ crossoverRegularScalarEdges D, M i‖ *
    crossoverRankOneMixedDefectRadialIntegral D n a b y P Q

set_option maxHeartbeats 2500000 in
theorem exists_crossoverRankOneMixedAngularDensity_le {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε C K ρ c : ℝ, 0<ε ∧ ε≤1 ∧ 0<C ∧ 1≤K ∧ 0<ρ ∧ ρ<1 ∧ 0<c ∧ ∃ N : ℕ,
      ∀ n≥N, ∀ (l : ℕ), 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (b y : Fin (l+1) → ℝ) (D : Finset (Fin (l+1))),
      (∑ i, b i)=0 → (∀ i ∉ D, |b i|≤ε ∧ |y i|≤ε) → (∀ i, |y i|≤Real.pi) →
      let I := Fin (l+1) × (Fin 1 × Fin 1)
      ∀ (P : Matrix (I ⊕ I) (Fin 2) ℂ) (Q : Matrix (Fin 2) (I ⊕ I) ℂ),
      Pᴴ*P=1 → Q*Qᴴ=1 →
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let W := (n+1:ℝ)
      let q := ‖a‖^2
      crossoverRankOneMixedAngularDensity D n a b y P Q ≤ ENNReal.ofReal
        (C*K^D.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖ *
          (crossoverRadialGammaConstant n W q)^(l+1) *
          Real.exp (C*((∑ i ∈ D, |b i|)+(∑ i, (b₀ i)^2)+(∑ i, (y₀ i)^2)+
            ((l+1:ℕ):ℝ)*ρ^(n+1)) - W*∑ i, crossoverRankOneMixedAngularEnergy q c D y i)) := by
  obtain ⟨ε₀,C₀,K₀,ρ₀,c,C₁,hε₀,hC₀,hK₀,hρ₀,hρ₀',hc,hC₁,N₀,H₀⟩ :=
    exists_crossoverRankOneMixedDefectRadialIntegral_le hδ hδ₁
  obtain ⟨η,ρ₁,C₂,hη,hρ₁,hρ₁',hC₂,N₁,H₁⟩ :=
    exists_crossoverRankOneRegularAngularProduct_le (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  let K := max 1 K₀*(max 1 C₁)^2
  let ρ := max ρ₀ ρ₁
  let C := C₀+C₂+2
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))
  refine ⟨min ε₀ (min (η/2) 1),C,K,ρ,c,lt_min hε₀ (lt_min (half_pos hη) zero_lt_one),
    (min_le_right _ _).trans (min_le_right _ _),by unfold C; positivity,hK,
    hρ₀.trans_le (le_max_left _ _),max_lt hρ₀' hρ₁',hc,max N₀ N₁,?_⟩
  intro n hn l hl a ha b y D hb hGood hy I P Q hP hQ b₀ y₀ W q
  let prev₀ := (finRotate (l+1)).symm
  let A := crossoverRegularScalarEdges D
  let E := crossoverRankOneRadialDefectSites D
  let G := crossoverRadialGammaConstant n W q
  let F := ‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖
  let U := ∑ i ∈ D, |b i|
  let V := ∑ i, (b₀ i)^2
  let Y := ∑ i, (y₀ i)^2
  let m (i : Fin (l+1)) := crossoverRankOneRadialMoment n 0 W (q:ℂ)
    (crossoverRankOneAngularFactor (y (prev₀ i)) (y i))
  let e (i : Fin (l+1)) := crossoverRankOneRegularAngularEnergy q (y (prev₀ i)) (y i)
  let z (i : Fin (l+1)) := (y (prev₀ i))^2+(y i)^2
  have hW : 0 < W := by unfold W; positivity
  have hG : 0 ≤ G := by unfold G crossoverRadialGammaConstant; positivity
  have hq : q ≤ 1-δ := by unfold q; linarith only [ha]
  have hGood' (i : Fin (l+1)) (hi : i ∉ D) : |b i| ≤ ε₀ ∧ |y i| ≤ ε₀ :=
    ⟨(hGood i hi).1.trans (min_le_left _ _),(hGood i hi).2.trans (min_le_left _ _)⟩
  have hLocal (i : Fin (l+1)) (hi : i ∈ A) : |y (prev₀ i)|+|y i|≤η := by
    have hi' := (Finset.mem_filter.mp hi).2
    have h₀ := (hGood _ hi'.1).2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h₁ := (hGood _ hi'.2).2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h₀,h₁]
  have hReg : ‖∏ i ∈ A, m i‖ ≤ G^A.card * Real.exp ((A.card:ℝ)*C₂*ρ₁^(n+1) +
      ∑ i ∈ A, (-W*e i+(2/3)*z i)) :=
    H₁ n ((le_max_right _ _).trans hn) (sq_nonneg ‖a‖) hq A (y ∘ prev₀) y hLocal
  have hBad := H₀ n ((le_max_left _ _).trans hn) l hl a ha b y D hb hGood' hy P Q hP hQ
  change _ ≤ ENNReal.ofReal (C₀*K₀^D.card*F*
    Real.exp (C₀*(U+V+Y+((l+1:ℕ):ℝ)*ρ₀^(n+1)))) *
    (∏ i ∈ E, ENNReal.ofReal (C₁*G*Real.exp (-c*W*z i))) at hBad
  have hProd : (∏ i ∈ E, ENNReal.ofReal (C₁*G*Real.exp (-c*W*z i))) =
      ENNReal.ofReal ((C₁*G)^E.card*Real.exp (∑ i ∈ E, -c*W*z i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),Finset.prod_mul_distrib,
      Finset.prod_const,Real.exp_sum]
  have hComp : E = Aᶜ := crossoverRankOneRadialDefectSites_eq_compl D
  have hCard : A.card+E.card=l+1 := by
    rw [hComp,Finset.card_add_card_compl,Fintype.card_fin]
  have hEnergy : (∑ i ∈ A, -W*e i)+(∑ i ∈ E, -c*W*z i) =
      -W*∑ i, crossoverRankOneMixedAngularEnergy q c D y i := by
    rw [Finset.mul_sum,← Finset.sum_add_sum_compl A]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [crossoverRankOneMixedAngularEnergy,ite_eq_left (show i ∈ crossoverRegularScalarEdges D from hi)]
    · rw [hComp]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ∉ A := Finset.mem_compl.mp hi
      simp only [crossoverRankOneMixedAngularEnergy,show i ∉ crossoverRegularScalarEdges D from hi',ite_false,z]
      ring
  have hZ : (∑ i ∈ A, z i) ≤ 2*Y := by
    let z₀ (i : Fin (l+1)) := (y₀ (prev₀ i))^2+(y₀ i)^2
    have h₀ : (∑ i ∈ A, z i)=(∑ i ∈ A, z₀ i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hp : prev₀ i ∉ D := hi'.1
      simp only [z,z₀,y₀,crossoverCutScalarIncrements,hp,hi'.2,ite_false]
    rw [h₀]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ by unfold z₀; positivity)).trans_eq ?_
    unfold z₀
    rw [Finset.sum_add_distrib,Equiv.sum_comp prev₀ (fun i ↦ (y₀ i)^2),two_mul]
  have hK' : K₀^D.card*C₁^E.card ≤ K^D.card := by
    unfold K
    rw [mul_pow,← pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ hK₀.le (le_max_right _ _) _)
      ((pow_le_pow_left₀ hC₁.le (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (card_crossoverRankOneRadialDefectSites_le D))) (by positivity) (by positivity)
  let X := C₀*(U+V+Y+((l+1:ℕ):ℝ)*ρ₀^(n+1)) +
    (A.card:ℝ)*C₂*ρ₁^(n+1) + (2/3)*(∑ i ∈ A, z i)
  have hX : X ≤ C*(U+V+Y+((l+1:ℕ):ℝ)*ρ^(n+1)) := by
    have haCard : (A.card:ℝ) ≤ ((l+1:ℕ):ℝ) := by
      exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin _)
    have h₀ := pow_le_pow_left₀ hρ₀.le (le_max_left ρ₀ ρ₁) (n+1)
    have h₁ := pow_le_pow_left₀ hρ₁.le (le_max_right ρ₀ ρ₁) (n+1)
    let N : ℝ := ((l+1:ℕ):ℝ)
    have hUVY : 0 ≤ U+V+Y := by unfold U V Y; positivity
    have h₀' : C₀*(U+V+Y+N*ρ₀^(n+1)) ≤ C₀*(U+V+Y+N*ρ^(n+1)) := by
      gcongr
    have h₁' : (A.card:ℝ)*C₂*ρ₁^(n+1) ≤ N*C₂*ρ^(n+1) := by
      gcongr
    have hZ' := mul_le_mul_of_nonneg_left hZ (show (0:ℝ)≤2/3 by norm_num)
    have hN : 0 ≤ N*ρ^(n+1) := by unfold N ρ; positivity
    have hY : 0 ≤ Y := by unfold Y; positivity
    change C₀*(U+V+Y+N*ρ₀^(n+1))+(A.card:ℝ)*C₂*ρ₁^(n+1)+(2/3)*(∑ i ∈ A, z i) ≤ _
    unfold C
    nlinarith only [h₀',h₁',hZ',mul_nonneg hC₂.le hUVY,mul_nonneg hC₂.le hN,
      show 0≤U by unfold U; positivity,show 0≤V by unfold V; positivity,hN,hY]
  unfold crossoverRankOneMixedAngularDensity
  rw [hProd] at hBad
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hReg) hBad).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hExpSum : ((A.card:ℝ)*C₂*ρ₁^(n+1) + ∑ i ∈ A, (-W*e i+(2/3)*z i)) +
      (C₀*(U+V+Y+((l+1:ℕ):ℝ)*ρ₀^(n+1)) + ∑ i ∈ E, -c*W*z i) =
      X-W*∑ i, crossoverRankOneMixedAngularEnergy q c D y i := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hEnergy ⊢
    unfold X
    linarith only [hEnergy]
  calc
    _ = C₀*(K₀^D.card*C₁^E.card)*F*G^(l+1) *
        Real.exp (X-W*∑ i, crossoverRankOneMixedAngularEnergy q c D y i) := by
      rw [mul_pow,congrArg (fun k : ℕ ↦ G^k) hCard.symm,pow_add G A.card E.card,← hExpSum]
      simp only [Real.exp_add]
      ring
    _ ≤ _ := by
      have hC : C₀ ≤ C := by unfold C; linarith only [hC₂]
      gcongr

end NHBandPoisson
