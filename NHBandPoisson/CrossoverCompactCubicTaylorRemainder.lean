module

public import NHBandPoisson.CrossoverCompactInverseQuadratic
public import NHBandPoisson.CrossoverCompactQuarticSymmetry
public import NHBandPoisson.GinibreAngularMixedCubicBounds

/-! The cubic action after nonlinear inversion consists of its linear
filter value and a quartic commutator variation, up to fifth order. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 5000000 in
theorem norm_ginibreAngularMixedCubic_sub_linearTerm_le (X Y A B : M)
    {R S r : ℝ} (hR : 0≤R) (hS : 0≤S) (hr : 0≤r) (hr₁ : r≤1)
    (hX : ‖X‖≤R*r) (hY : ‖Y‖≤R*r) (hA : ‖A‖≤S*r^2) (hB : ‖B‖≤S*r^2) :
    ‖ginibreAngularMixedCubic (X+A) (Y+B)-ginibreAngularMixedCubic X Y-
      crossoverAngularMixedCubicVariation X Y A B‖≤(k:ℝ)*(6*R+2*S)*S^2*r^5 := by
  let D := A*Y^2+X*(B*Y+Y*B)-(A*X+X*A)*Y-X^2*B
  let E := (X+A)*B^2+A*(B*Y+Y*B)-((A*X+X*A)*B+A^2*(Y+B))
  have he : (X+A)*(Y+B)^2-(X+A)^2*(Y+B)-(X*Y^2-X^2*Y)-D=E := by
    dsimp only [D,E]
    noncomm_ring
  have hTrace : ginibreAngularMixedCubic (X+A) (Y+B)-ginibreAngularMixedCubic X Y-
      crossoverAngularMixedCubicVariation X Y A B=E.trace := by
    have hD : D.trace=crossoverAngularMixedCubicVariation X Y A B :=
      trace_crossoverAngularMixedCubic_linearTerm _ _ _ _
    unfold ginibreAngularMixedCubic
    rw [← hD,← Matrix.trace_sub,← Matrix.trace_sub,he]
  have hr₂ : r^2≤r := by rw [pow_two]; exact mul_le_of_le_one_right hr hr₁
  have hXA : ‖X+A‖≤(R+S)*r := by
    refine (norm_add_le _ _).trans ((add_le_add hX (hA.trans
      (mul_le_mul_of_nonneg_left hr₂ hS))).trans_eq (by ring))
  have hYB : ‖Y+B‖≤(R+S)*r := by
    refine (norm_add_le _ _).trans ((add_le_add hY (hB.trans
      (mul_le_mul_of_nonneg_left hr₂ hS))).trans_eq (by ring))
  have hA₂ : ‖A^2‖≤(S*r^2)^2 := (norm_pow_le' A (by decide : 0<(2:ℕ))).trans (by gcongr)
  have hB₂ : ‖B^2‖≤(S*r^2)^2 := (norm_pow_le' B (by decide : 0<(2:ℕ))).trans (by gcongr)
  have hBY : ‖B*Y+Y*B‖≤2*R*S*r^3 := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    calc
      _ ≤ (S*r^2)*(R*r)+(R*r)*(S*r^2) := by gcongr
      _ = _ := by ring
  have hAX : ‖A*X+X*A‖≤2*R*S*r^3 := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    calc
      _ ≤ (S*r^2)*(R*r)+(R*r)*(S*r^2) := by gcongr
      _ = _ := by ring
  have h₁ : ‖(X+A)*B^2‖≤((R+S)*r)*(S*r^2)^2 := (norm_mul_le _ _).trans (by gcongr)
  have h₂ : ‖A*(B*Y+Y*B)‖≤(S*r^2)*(2*R*S*r^3) := (norm_mul_le _ _).trans (by gcongr)
  have h₃ : ‖(A*X+X*A)*B‖≤(2*R*S*r^3)*(S*r^2) := (norm_mul_le _ _).trans (by gcongr)
  have h₄ : ‖A^2*(Y+B)‖≤(S*r^2)^2*((R+S)*r) := (norm_mul_le _ _).trans (by gcongr)
  have hE : ‖E‖≤(6*R+2*S)*S^2*r^5 := by
    unfold E
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
      ((norm_add_le _ _).trans (add_le_add h₃ h₄))).trans_eq (by ring))
  rw [hTrace]
  exact (norm_trace_le_card_mul_ginibreMatrixOperatorNorm E).trans
    ((mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)).trans_eq (by ring))

set_option maxHeartbeats 6000000 in
theorem exists_norm_crossoverCompactInverseCubic_sum_sub_quartic_le (hk : 0<k) {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax : qMax<1) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ (l : ℕ) (q : ℝ),q∈Icc (0:ℝ) qMax →
      ∀ (ξ : Fin (l+1)→M) (r : ℝ),(∀ i,‖ξ i‖≤r) → r≤δ →
      let prev := ((finRotate (l+1)).symm : Fin (l+1)→Fin (l+1))
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let ζ := ginibreCyclicIncrementTransfer prev β₀ β₁ ξ
      let Ψ := ginibreCyclicLinearFilterInverse (E:=M) prev β₀ β₁ (l+1)
      let Y := Ψ ζ
      let Q := Ψ (crossoverCompactFilteredCommutator prev β₀ β₁ Y)
      ‖(∑ i : Fin (l+1),ginibreAngularMixedCubic (ξ (prev i)) (ξ i))-
        (∑ i : Fin (l+1),(ginibreAngularMixedCubic (Y (prev i)) (Y i)+
          crossoverAngularMixedCubicVariation (Y (prev i)) (Y i) (-(Q (prev i))) (-(Q i))))‖≤
        C*(l+1:ℝ)*r^5 := by
  obtain ⟨D,d,hD,hd,hApprox⟩ := exists_norm_crossoverCompactInverse_sub_quadratic_le hk hqMax₀ hqMax
  let C := (k:ℝ)*(6*(1+2*D)^2*D+8*D^3)
  refine ⟨C,min 1 d,by unfold C; positivity,lt_min zero_lt_one hd,?_⟩
  intro l q hq ξ r hξ hr prev β₀ β₁ ζ Ψ Y Q
  obtain ⟨hY,hQ,_,hR⟩ := hApprox l q hq ξ r hξ (hr.trans (min_le_right _ _))
  have hr₀ : 0≤r := (norm_nonneg (ξ 0)).trans (hξ 0)
  have hr₁ : r≤1 := hr.trans (min_le_left _ _)
  have hr₂ : r^2≤r := by rw [pow_two]; exact mul_le_of_le_one_right hr₀ hr₁
  let F (i : Fin (l+1)) := ginibreAngularMixedCubic (ξ (prev i)) (ξ i)
  let H (i : Fin (l+1)) := ginibreAngularMixedCubic (Y (prev i)) (Y i)+
    crossoverAngularMixedCubicVariation (Y (prev i)) (Y i) (-(Q (prev i))) (-(Q i))
  have hSmall (i : Fin (l+1)) : ‖Y i-Q i‖≤(1+2*D)*r := by
    refine (norm_sub_le _ _).trans ((add_le_add (hY i)
      ((hQ i).trans (mul_le_mul_of_nonneg_left hr₂ hD.le))).trans ?_)
    nlinarith only [hr₀]
  have hLarge (i : Fin (l+1)) : ‖ξ i‖≤(1+2*D)*r :=
    (hξ i).trans (by nlinarith only [mul_nonneg hD.le hr₀])
  have hLoc (i : Fin (l+1)) : ‖F i-H i‖≤C*r^5 := by
    let V := ginibreAngularMixedCubic (Y (prev i)-Q (prev i)) (Y i-Q i)
    have h₁ : ‖F i-V‖≤6*(k:ℝ)*((1+2*D)*r)^2*(D*r^3) :=
      norm_ginibreAngularMixedCubic_sub_le _ _ _ _ (hLarge _) (hLarge _) (hSmall _) (hSmall _) (hR _) (hR _)
    have h₂ : ‖V-H i‖≤(k:ℝ)*(6*D+2*D)*D^2*r^5 := by
      have h := norm_ginibreAngularMixedCubic_sub_linearTerm_le (Y (prev i)) (Y i) (-(Q (prev i))) (-(Q i))
        hD.le hD.le hr₀ hr₁ (hY _) (hY _) (by rw [norm_neg]; exact hQ _) (by rw [norm_neg]; exact hQ _)
      simpa only [V,H,sub_eq_add_neg,neg_add,add_assoc] using h
    exact (norm_sub_le_norm_sub_add_norm_sub _ V _).trans ((add_le_add h₁ h₂).trans_eq (by unfold C; ring))
  change ‖(∑ i,F i)-(∑ i,H i)‖≤_
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i,‖F i-H i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (l+1),C*r^5 := Finset.sum_le_sum fun i _ ↦ hLoc i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring

end NHBandPoisson
