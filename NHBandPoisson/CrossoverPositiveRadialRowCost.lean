module

public import NHBandPoisson.CrossoverPositivePhysicalRowCost
public import NHBandPoisson.CrossoverWishartRadialDefectRows

/-! The row product separates the positive site charge and the radial
outliers. The factor in the number of rows is polynomial in ring size. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

set_option maxHeartbeats 3800000 in
theorem prod_crossoverPhysicalDefectRowCost_le_positive_radial
    (x : X) (D S : Finset J) (R : J → M) (p : ℕ) {r H : ℝ}
    (hr : r ≤ 1) (hH : 0 ≤ H)
    (hSmall : ∀ i ∉ D, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ 1/8)
    (hR : crossoverWishartRadiusDefectSites r R ⊆ S) :
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let B (i : J) := (1+‖g i‖+‖h i‖)^4
    let c := ∑ i ∈ D, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
      schurScalarCoercivityConstant)
    (∏ i ∈ S, (H*(B i*B (finRotate (l+1) i)*(1+‖R i‖)))^p) ≤
      ((3*5^8*H)^(p*S.card)*Real.exp (8*(p:ℝ)*c)) *
        (∏ i ∈ crossoverWishartRadiusDefectSites r R, (1+‖R i‖)^p) := by
  intro g h B c
  let T := crossoverWishartRadiusDefectSites r R
  have hRadial : (∏ i ∈ S, (1+‖R i‖)) ≤ 3^S.card*(∏ i ∈ T, (1+‖R i‖)) := by
    have hPoint (i : J) : 1+‖R i‖ ≤ 3*(if i∈T then 1+‖R i‖ else 1) := by
      by_cases hi : i∈T
      · rw [ite_eq_left hi]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
      · rw [ite_eq_right hi]
        have hTube : ‖R i-(1:M)‖ ≤ r := by
          simpa [T,crossoverWishartRadiusDefectSites,crossoverWishartRadiusDefect,not_lt] using hi
        have hn : ‖R i‖ ≤ ‖R i-(1:M)‖+1 := by
          simpa only [sub_add_cancel,norm_one] using norm_add_le (R i-(1:M)) (1:M)
        linarith only [hn,hTube,hr]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hPoint i)).trans_eq ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const,← Finset.prod_filter,
      show S.filter (· ∈ T) = T by
        ext i
        exact ⟨fun hi => (Finset.mem_filter.mp hi).2, fun hi => Finset.mem_filter.mpr ⟨hR hi,hi⟩⟩]
  have hFrame := prod_crossoverPhysicalDefectRowFrameCost_le x D S hSmall
  dsimp only at hFrame
  conv_lhs => rw [Finset.prod_pow]
  simp only [Finset.prod_mul_distrib,Finset.prod_const]
  have hFrame₀ : 0 ≤ ∏ i ∈ S, B i*B (finRotate (l+1) i) :=
    Finset.prod_nonneg (fun _ _ => by unfold B; positivity)
  have hRadial₀ : 0 ≤ ∏ i ∈ S, (1+‖R i‖) := Finset.prod_nonneg (fun _ _ => by positivity)
  have hProd := mul_le_mul_of_nonneg_left (mul_le_mul hFrame hRadial hRadial₀ (by positivity))
    (pow_nonneg hH S.card)
  have hBProd : (∏ i ∈ S, B i)*(∏ i ∈ S, B (finRotate (l+1) i)) =
      ∏ i ∈ S, B i*B (finRotate (l+1) i) := Finset.prod_mul_distrib.symm
  rw [hBProd]
  refine (pow_le_pow_left₀ (by positivity) hProd p).trans_eq ?_
  have he : H^S.card * (((5:ℝ)^(8*S.card)*Real.exp (8*c)) *
      (3^S.card * ∏ i ∈ T, (1+‖R i‖))) =
      (((3*5^8*H:ℝ)^S.card)*Real.exp (8*c)) * (∏ i ∈ T, (1+‖R i‖)) := by
    rw [mul_pow, mul_pow, ← pow_mul]
    ring
  rw [he,mul_pow,mul_pow,← pow_mul, mul_comm S.card p,← Real.exp_nat_mul,← Finset.prod_pow]
  congr 3
  ring

end NHBandPoisson
