module

public import NHBandPoisson.CrossoverCompactAngularQuartic
public import NHBandPoisson.CrossoverCompactCubicTaylorRemainder
public import NHBandPoisson.CrossoverCompactQuadraticEnergy
public import NHBandPoisson.CrossoverCompactLogDetQuadratic
public import NHBandPoisson.GinibreCyclicAngularAction

/-! The compact cyclic action through fourth order in the inverse
heat chart, with the finite-rank determinant term kept to second order. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem exists_norm_sum_compactOrdinaryAngularLog_sub_quartic_le (hk : 0<k) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ {J : Type} [Fintype J] (p : J ≃ J)
      (ξ : J→M) {q r : ℝ},q∈Icc (0:ℝ) 1 → (∀ i,‖ξ i‖≤r) → r≤δ →
      ‖(∑ i,ginibreOrdinaryAngularLog q (ξ (p i)) (ξ i))-
        (∑ i,(ginibreAngularLogQuadratic q (ξ (p i)) (ξ i)+ginibreAngularLogCubic q (ξ (p i)) (ξ i)+
          crossoverCompactAngularLogQuartic q (ξ (p i)) (ξ i)))‖≤C*(Fintype.card J:ℝ)*r^5 := by
  obtain ⟨C,δ,hC,hδ,hLocal⟩ := exists_norm_crossoverCompactAngularAction_sub_quartic_le hk
  refine ⟨C,δ,hC,hδ,?_⟩
  intro J _ p ξ q r hq hξ hr
  let A (i : J) := ginibreOrdinaryAngularLog q (ξ (p i)) (ξ i)
  let b (i : J) := ginibreAngularLogLinear q (ξ (p i)) (ξ i)
  let Q (i : J) := ginibreAngularLogQuadratic q (ξ (p i)) (ξ i)
  let T (i : J) := ginibreAngularLogCubic q (ξ (p i)) (ξ i)
  let P (i : J) := crossoverCompactAngularLogQuartic q (ξ (p i)) (ξ i)
  have hSite (i : J) : ‖A i-(b i+Q i+T i+P i)‖≤C*r^5 :=
    hLocal _ _ hq (hξ _) (hξ i) hr
  have hLin : (∑ i,b i)=0 := sum_ginibreAngularLogLinear_eq_zero p q ξ
  have hEq : (∑ i,A i)-(∑ i,(Q i+T i+P i))=∑ i,(A i-(b i+Q i+T i+P i)) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hLin,zero_add]
  change ‖(∑ i,A i)-(∑ i,(Q i+T i+P i))‖≤_
  rw [hEq]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hSite i).trans_eq
    (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring))

set_option maxHeartbeats 5500000 in
theorem exists_norm_crossoverCompactAction_sub_heatTaylor_le (hk : 0<k) {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ (l : ℕ) {q W : ℝ},q∈Icc (0:ℝ) qMax → 0≤W →
      ∀ (ξ : Fin (l+1)→M) {r : ℝ},(∀ i,(ξ i).IsHermitian ∧ ‖ξ i‖≤r) → r≤δ →
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let ζ := ginibreCyclicIncrementTransfer p β₀ β₁ ξ
      let Ψ := ginibreCyclicLinearFilterInverse (E:=M) p β₀ β₁ (l+1)
      let Y := Ψ ζ
      let Q := Ψ (crossoverCompactFilteredCommutator p β₀ β₁ Y)
      let H : ℝ := -((1-q)/3)*(∑ i,ginibreHilbertSchmidtSq (ζ i))
      let K : ℝ := -((1-q)/3)*(∑ i,crossoverCompactFilterCommutatorSq q (ξ (p i)) (ξ i))/12
      let P := ∑ i,crossoverCompactAngularLogQuartic q (ξ (p i)) (ξ i)
      let T := Complex.I/54*(∑ i,(ginibreAngularMixedCubic (Y (p i)) (Y i)+
        crossoverAngularMixedCubicVariation (Y (p i)) (Y i) (-(Q (p i))) (-(Q i))))
      let F := (W:ℂ)*((H:ℂ)+(K:ℂ)+P+T)-(k:ℂ)*(crossoverCompactLogDetQuadratic p ξ:ℂ)
      ‖ginibreCyclicOrdinaryAngularAction p W q ξ-F‖≤C*(l+1:ℝ)*(W*r^5+r^3) := by
  obtain ⟨A,a,hA,ha,hSite⟩ := exists_norm_sum_compactOrdinaryAngularLog_sub_quartic_le hk
  obtain ⟨B,b,hB,hb,hQuad⟩ := exists_norm_sum_crossoverCompactQuadraticEnergy_sub_quartic_le hk hqMax₀ hqMax₁
  obtain ⟨D,d,hD,hd,hCubic⟩ := exists_norm_crossoverCompactInverseCubic_sum_sub_quartic_le hk hqMax₀ hqMax₁
  obtain ⟨E,e,hE,he,hDet⟩ := exists_norm_sum_ginibreOrdinaryAngularLog_zero_sub_quadratic_le hk
  let C := A+B+D/54+(k:ℝ)*E
  refine ⟨C,min a (min b (min d e)),by dsimp only [C]; positivity,lt_min ha (lt_min hb (lt_min hd he)),?_⟩
  intro l q W hq hW ξ r hξ hr p β₀ β₁ ζ Ψ Y Q H K P T F
  have hr₀ : 0≤r := (norm_nonneg (ξ 0)).trans (hξ 0).2
  let S := ∑ i,ginibreOrdinaryAngularLog q (ξ (p i)) (ξ i)
  let S₀ := ∑ i,ginibreOrdinaryAngularLog 0 (ξ (p i)) (ξ i)
  let S₂ := ∑ i,ginibreAngularLogQuadratic q (ξ (p i)) (ξ i)
  let S₃ := ∑ i,ginibreAngularLogCubic q (ξ (p i)) (ξ i)
  let Δ := crossoverCompactLogDetQuadratic p ξ
  let L : ℝ := l+1
  have hS : ‖S-(S₂+S₃+P)‖≤A*L*r^5 := by
    have h := hSite p ξ ⟨hq.1,hq.2.trans hqMax₁.le⟩ (fun i ↦ (hξ i).2) (hr.trans (min_le_left _ _))
    simpa only [L,S,S₂,S₃,P,Finset.sum_add_distrib,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using h
  have hS₂ : ‖S₂-((H:ℂ)+(K:ℂ))‖≤B*L*r^5 := by
    have h := hQuad p ξ (fun i ↦ (hξ i).1) hq hr₀ (fun i ↦ (hξ i).2)
      (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hEq : (H:ℂ)+(K:ℂ)=
        ((-((1-q)/3)*((∑ i,ginibreHilbertSchmidtSq (ζ i))+
          (∑ i,crossoverCompactFilterCommutatorSq q (ξ (p i)) (ξ i))/12):ℝ):ℂ) := by
      dsimp only [H,K]
      push_cast
      ring
    rw [hEq]
    simpa only [L,S₂,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using h
  have hS₃ : ‖S₃-T‖≤(D/54)*L*r^5 := by
    have h := hCubic l q hq ξ r (fun i ↦ (hξ i).2)
      (hr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hBnd : ‖(∑ i,ginibreAngularMixedCubic (ξ (p i)) (ξ i))-
        (∑ i,(ginibreAngularMixedCubic (Y (p i)) (Y i)+
        crossoverAngularMixedCubicVariation (Y (p i)) (Y i) (-(Q (p i))) (-(Q i))))‖≤D*L*r^5 := h
    dsimp only [S₃,T]
    rw [sum_ginibreAngularLogCubic_eq_mixed p q ξ,← mul_sub,norm_mul,norm_div,Complex.norm_I,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left hBnd (by positivity)).trans_eq (by ring)
  have hS₀ : ‖S₀-(Δ:ℂ)‖≤E*L*r^3 := by
    have h := hDet p ξ (fun i ↦ (hξ i).1) hr₀
      (hr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) (fun i ↦ (hξ i).2)
    simpa only [S₀,Δ,L,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using h
  have hSum : ‖S-((H:ℂ)+(K:ℂ)+P+T)‖≤(A+B+D/54)*L*r^5 := by
    rw [show S-((H:ℂ)+(K:ℂ)+P+T)=(S-(S₂+S₃+P))+(S₂-((H:ℂ)+(K:ℂ)))+(S₃-T) by abel]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hS hS₂)) hS₃).trans_eq
      (by ring))
  have hEq : ginibreCyclicOrdinaryAngularAction p W q ξ-F =
      (W:ℂ)*(S-((H:ℂ)+(K:ℂ)+P+T))-(k:ℂ)*(S₀-(Δ:ℂ)) := by
    dsimp only [ginibreCyclicOrdinaryAngularAction,F,S,S₀,Δ]
    ring
  rw [hEq]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hW,Complex.norm_natCast]
  calc
    _ ≤ W*((A+B+D/54)*L*r^5)+(k:ℝ)*(E*L*r^3) :=
      add_le_add (mul_le_mul_of_nonneg_left hSum hW) (mul_le_mul_of_nonneg_left hS₀ (Nat.cast_nonneg k))
    _ ≤ C*(l+1:ℝ)*(W*r^5+r^3) := by
      change _≤C*L*(W*r^5+r^3)
      have h₁ : 0≤(k:ℝ)*E*L*(W*r^5) := by dsimp only [L]; positivity
      have h₂ : 0≤(A+B+D/54)*L*r^3 := by dsimp only [L]; positivity
      dsimp only [C]
      nlinarith only [h₁,h₂]

end NHBandPoisson
