module

public import NHBandPoisson.GinibreIncrementLinearError

/-! Uniform errors for the linear approximation to the nonlinear angular transfer. -/

@[expose] public noncomputable section

open Matrix Function Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem exists_norm_ginibreCyclicIncrement_sub_linearInverse_le (hk : 0 < k) {qMax : ℝ}
    (hqMax₀ : 0 ≤ qMax) (hqMax₁ : qMax < 1) :
    ∃ C δ ρ : ℝ, 0 < C ∧ 0 < δ ∧ 0≤ρ ∧ ρ<1 ∧
      ∀ (l : ℕ), ∀ q ∈ Icc (0:ℝ) qMax, ∀ ξ : Fin (l+1) → M,
        (∀ j, ‖ξ j‖≤δ) →
        let prev := ((finRotate (l+1)).symm : Fin (l+1) → Fin (l+1))
        let β₀ := ginibreAngularIncrementWeight q
        let β₁ := 1-β₀
        let ζ := ginibreCyclicIncrementTransfer prev β₀ β₁ ξ
        ∀ j, ‖ξ j-ginibreCyclicLinearFilterInverse prev β₀ β₁ (l+1) ζ j‖ ≤
          C*∑ m ∈ Finset.range (l+1), ρ^m*(‖ξ (prev (prev^[m] j))‖^2+‖ξ (prev^[m] j)‖^2) := by
  obtain ⟨ρ,⟨hρ₀,hρ₁⟩,hRatio⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax₁
  obtain ⟨A,δ,hA,hδ,hLocal⟩ := exists_norm_ginibreCyclicIncrementTransfer_sub_linear_le (k:=k) hk hqMax₀ hqMax₁
  let C := (2/(1-ρ))*A
  have hC : 0 < C := mul_pos (div_pos (by norm_num) (sub_pos.mpr hρ₁)) hA
  refine ⟨C,δ,ρ,hC,hδ,hρ₀,hρ₁,fun l q hq ξ hξ ↦ ?_⟩
  let prev : Fin (l+1) → Fin (l+1) := (finRotate (l+1)).symm
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let ζ := ginibreCyclicIncrementTransfer prev β₀ β₁ ξ
  have hβ : 1/2≤β₁ := (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax₁)).1
  have hErr (i : Fin (l+1)) : ‖ginibreCyclicLinearFilter prev β₀ β₁ ξ i-ζ i‖≤
      A*(‖ξ (prev i)‖^2+‖ξ i‖^2) := by
    rw [norm_sub_rev]
    exact hLocal q hq _ _ (hξ _) (hξ _)
  dsimp only
  intro j
  refine (norm_sub_ginibreCyclicLinearFilterInverse_le prev β₀ β₁ (l+1) (Nat.succ_pos l)
    (ginibreFinRotateSymm_iterate_cycle l) hρ₁ hβ (hRatio q hq) ξ ζ j).trans ?_
  calc
    _ ≤ (2/(1-ρ))*∑ m ∈ Finset.range (l+1),
        ρ^m*(A*(‖ξ (prev (prev^[m] j))‖^2+‖ξ (prev^[m] j)‖^2)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hErr (prev^[m] j)) (pow_nonneg hρ₀ _)) (by positivity)
    _ = _ := by
      unfold C
      rw [mul_assoc]
      apply congrArg (fun t : ℝ ↦ (2/(1-ρ))*t)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring

theorem exists_abs_sum_ginibreCyclicIncrementTransfer_sq_sub_linear_le (hk : 0 < k) {qMax : ℝ}
    (hqMax₀ : 0 ≤ qMax) (hqMax₁ : qMax < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {J : Type} [Fintype J] (prev : J ≃ J),
      ∀ q ∈ Icc (0:ℝ) qMax, ∀ ξ : J → M, (∀ j, (ξ j).IsHermitian) → (∀ j, ‖ξ j‖≤δ) →
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      |(∑ j, ginibreHilbertSchmidtSq (ginibreCyclicIncrementTransfer prev β₀ β₁ ξ j))-
          (∑ j, ginibreHilbertSchmidtSq (ginibreCyclicLinearFilter prev β₀ β₁ ξ j))| ≤
        C*∑ j, ‖ξ j‖^4 := by
  obtain ⟨A,d,hA,hd,hLocal⟩ := exists_abs_ginibreHilbertSchmidtSq_logProduct_sub_add_le (k:=k) hk
  obtain ⟨B,hB,hBound⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  have hB₀ : 0 < B := by linarith
  refine ⟨2*A*B^4,d/B,by positivity,div_pos hd hB₀,?_⟩
  intro J _ prev q hq ξ hξH hξ
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let f (j : J) := ginibreHilbertSchmidtSq (ginibreCyclicIncrementTransfer prev β₀ β₁ ξ j)
  let g (j : J) := ginibreHilbertSchmidtSq (ginibreCyclicLinearFilter prev β₀ β₁ ξ j)
  have h (j : J) : |f j-g j| ≤ (A*B^4)*(‖ξ (prev j)‖^4+‖ξ j‖^4) := by
    let r := max ‖ξ (prev j)‖ ‖ξ j‖
    have hδr : r≤d/B := max_le (hξ _) (hξ _)
    have hBr : B*r≤d := by rw [mul_comm]; exact (le_div_iff₀ hB₀).mp hδr
    obtain ⟨hb,hc⟩ := hBound q hq
    have hx : ‖β₀ • ξ (prev j)‖≤B*r := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hb (le_max_left _ _) (norm_nonneg _) hB₀.le
    have hy : ‖β₁ • ξ j‖≤B*r := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hc (le_max_right _ _) (norm_nonneg _) hB₀.le
    have hR : r^4 ≤ ‖ξ (prev j)‖^4+‖ξ j‖^4 := by
      rcases le_total ‖ξ (prev j)‖ ‖ξ j‖ with h|h
      · unfold r; rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      · unfold r; rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ A*(B*r)^4 := hLocal _ _ ((hξH _).smul (IsSelfAdjoint.all β₀))
        ((hξH _).smul (IsSelfAdjoint.all β₁)) _ hx hy hBr
      _ = A*B^4*r^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  change |(∑ j, f j)-(∑ j, g j)|≤_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ h j).trans_eq ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,prev.sum_comp (fun j ↦ ‖ξ j‖^4)]
  ring

end NHBandPoisson
