module

public import NHBandPoisson.CrossoverRankOneMixedAngularBound

/-! The ordinary radial factors and the damaged-site Gaussian
penalties combine into the split angular action at one energy. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 2000000 in
theorem exists_crossoverRankOneSplitAngularProduct_le {q₀ : ℝ} (hq₀ : 0≤q₀) (hq₁ : q₀<1) :
    ∃ ε r C : ℝ, 0<ε ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, ∀ {q : ℝ}, 0≤q → q≤q₀ →
      ∀ (D : Finset (Fin (l+1))) (y : Fin (l+1)→ℝ), (∀ i∉D, |y i|≤ε) →
      ∀ (c C₁ : ℝ), 0≤C₁ →
      let W := (k+1:ℝ)
      let L := ((l+1:ℕ):ℝ)
      let G := crossoverRadialGammaConstant k W q
      let A := crossoverRegularScalarEdges D
      let E := crossoverRankOneRadialDefectSites D
      let p := Equiv.symm (finRotate (l+1))
      let s (i : Fin (l+1)) := (y (p i))^2+(y i)^2
      let M (i : Fin (l+1)) := crossoverRankOneRadialMoment k 0 W (q:ℂ)
        (crossoverRankOneAngularFactor (y (p i)) (y i))
      let y₀ := crossoverCutScalarIncrements D y
      ‖∏ i∈A,M i‖*(∏ i∈E,C₁*G*Real.exp (-c*W*s i))≤
        C₁^E.card*G^(l+1)*Real.exp (C*(L*r^(k+1)+(∑ i,(y₀ i)^2))-
          W*∑ i,crossoverRankOneMixedAngularEnergy q c D y i) := by
  obtain ⟨η,r,C,hη,hr,hr',hC,N,H⟩ := exists_crossoverRankOneRegularAngularProduct_le hq₀ hq₁
  refine ⟨η/2,r,C+2,half_pos hη,hr,hr',by positivity,N,?_⟩
  intro k hk l q hq hBulk D y hGood c C₁ hC₁ W L G A E p s M y₀
  let e (i : Fin (l+1)) := crossoverRankOneRegularAngularEnergy q (y (p i)) (y i)
  have hG : 0≤G := by unfold G W crossoverRadialGammaConstant; positivity
  have hLocal (i : Fin (l+1)) (hi : i∈A) : |y (p i)|+|y i|≤η := by
    have hh := (Finset.mem_filter.mp hi).2
    linarith only [hGood (p i) hh.1,hGood i hh.2]
  have hReg : ‖∏ i∈A,M i‖≤G^A.card*Real.exp ((A.card:ℝ)*C*r^(k+1)+
      ∑ i∈A,(-W*e i+(2/3)*s i)) :=
    H k hk hq hBulk A (y ∘ p) y hLocal
  have hComp : E=Aᶜ := crossoverRankOneRadialDefectSites_eq_compl D
  have hCard : A.card+E.card=l+1 := by
    rw [hComp,Finset.card_add_card_compl,Fintype.card_fin]
  have hEnergy : (∑ i∈A,-W*e i)+(∑ i∈E,-c*W*s i)=
      -W*∑ i,crossoverRankOneMixedAngularEnergy q c D y i := by
    rw [Finset.mul_sum,← Finset.sum_add_sum_compl A]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by
        rw [crossoverRankOneMixedAngularEnergy,ite_eq_left (show i∈crossoverRegularScalarEdges D from hi)]
    · rw [hComp]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i∉A := Finset.mem_compl.mp hi
      simp only [crossoverRankOneMixedAngularEnergy,show i∉crossoverRegularScalarEdges D from hi',ite_false,s]
      ring
  have hS : (∑ i∈A,s i)≤2*(∑ i,(y₀ i)^2) := by
    let s₀ (i : Fin (l+1)) := (y₀ (p i))^2+(y₀ i)^2
    have hs : (∑ i∈A,s i)=∑ i∈A,s₀ i := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      have hp : p i∉D := h.1
      simp only [s,s₀,y₀,crossoverCutScalarIncrements,hp,h.2,ite_false]
    rw [hs]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ by unfold s₀; positivity)).trans_eq ?_
    unfold s₀
    rw [Finset.sum_add_distrib,Equiv.sum_comp p (fun i ↦ (y₀ i)^2),two_mul]
  have hE : (∏ i∈E,C₁*G*Real.exp (-c*W*s i))=
      (C₁*G)^E.card*Real.exp (∑ i∈E,-c*W*s i) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Real.exp_sum]
  let X := (A.card:ℝ)*C*r^(k+1)+(2/3)*(∑ i∈A,s i)
  let Y := ∑ i,(y₀ i)^2
  have hX : X≤(C+2)*(L*r^(k+1)+Y) := by
    have hA : (A.card:ℝ)≤L := by
      unfold L
      exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin _)
    have h₀ := mul_le_mul_of_nonneg_right hA (show 0≤C*r^(k+1) by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hS (show 0≤(2:ℝ)/3 by norm_num)
    unfold X
    nlinarith only [h₀,h₁,show 0≤Y by unfold Y; positivity,show 0≤L*r^(k+1) by positivity,
      mul_nonneg hC.le (show 0≤Y by unfold Y; positivity)]
  have hSum : ((A.card:ℝ)*C*r^(k+1)+∑ i∈A,(-W*e i+(2/3)*s i))+
      (∑ i∈E,-c*W*s i)=X-W*∑ i,crossoverRankOneMixedAngularEnergy q c D y i := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hEnergy ⊢
    unfold X
    linarith only [hEnergy]
  rw [hE]
  refine (mul_le_mul_of_nonneg_right hReg (by positivity)).trans ?_
  calc
    _ = C₁^E.card*G^(l+1)*Real.exp (X-W*∑ i,crossoverRankOneMixedAngularEnergy q c D y i) := by
      let T₁ := (A.card:ℝ)*C*r^(k+1)+∑ i∈A,(-W*e i+(2/3)*s i)
      let T₂ := ∑ i∈E,-c*W*s i
      have hT : T₁+T₂=X-W*∑ i,crossoverRankOneMixedAngularEnergy q c D y i := hSum
      change G^A.card*Real.exp T₁*((C₁*G)^E.card*Real.exp T₂)=_
      rw [mul_pow,congrArg (fun d : ℕ ↦ G^d) hCard.symm,pow_add G A.card E.card,← hT,
        Real.exp_add T₁ T₂]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_right hX _)) (by positivity)

end NHBandPoisson
