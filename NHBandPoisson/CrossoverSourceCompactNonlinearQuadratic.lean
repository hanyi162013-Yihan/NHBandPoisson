module

public import NHBandPoisson.CrossoverCompactInverseQuadratic
public import NHBandPoisson.CrossoverSourceCompactFullFilterTraceZero
public import NHBandPoisson.CrossoverCompactVariationScaling

/-! The actual nonlinear compact log transfer changes the adjacent
source quadratic by a cubic error on a uniform small-log tube. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem crossoverSourceAngularInverseQuadratic_real_smul (c : ℝ) (A B : M) :
    crossoverSourceAngularInverseQuadratic (c • A) (c • B) =
      c^2 • crossoverSourceAngularInverseQuadratic A B := by
  have hPow (X : M) : (c • X)^2 = c^2 • X^2 := by
    rw [pow_two, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  rw [crossoverSourceAngularInverseQuadratic_eq, crossoverSourceAngularInverseQuadratic_eq, ← smul_sub c,
    hPow, hPow, hPow, ← smul_add (c^2), smul_comm (1/6 : ℂ) (c^2), smul_comm (1/9 : ℂ) (c^2),
    ← smul_sub]

private theorem norm_sq_sub_crossoverSource_compact_le (A B : M) :
    ‖A^2 - B^2‖ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
  rw [show A^2 - B^2 = (A - B) * A + B * (A - B) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring))

theorem norm_crossoverSourceAngularInverseQuadratic_sub_le
    (A B C D : M) {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) (hC : ‖C‖ ≤ r) (hD : ‖D‖ ≤ r)
    (hAC : ‖A - C‖ ≤ e) (hBD : ‖B - D‖ ≤ e) :
    ‖crossoverSourceAngularInverseQuadratic A B - crossoverSourceAngularInverseQuadratic C D‖ ≤
      2 * r * e := by
  have hFirst : ‖A^2 - C^2‖ ≤ (2*r)*e := by
    refine (norm_sq_sub_crossoverSource_compact_le _ _).trans (mul_le_mul ?_ hAC (norm_nonneg _) (by positivity))
    linarith only [hA, hC]
  have hSecond : ‖B^2 - D^2‖ ≤ (2*r)*e := by
    refine (norm_sq_sub_crossoverSource_compact_le _ _).trans (mul_le_mul ?_ hBD (norm_nonneg _) (by positivity))
    linarith only [hB, hD]
  have hCross : ‖(A - B)^2 - (C - D)^2‖ ≤ (4*r)*(2*e) := by
    refine (norm_sq_sub_crossoverSource_compact_le _ _).trans
      (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · have hX := norm_sub_le A B
      have hY := norm_sub_le C D
      linarith only [hA,hB,hC,hD,hX,hY]
    · rw [show (A-B) - (C-D) = (A-C) - (B-D) by abel]
      exact (norm_sub_le _ _).trans (by linarith only [hAC, hBD])
  simp only [crossoverSourceAngularInverseQuadratic_eq]
  rw [show (1/6:ℂ) • (A^2 + B^2) - (1/9:ℂ) • (A-B)^2 -
      ((1/6:ℂ) • (C^2+D^2) - (1/9:ℂ) • (C-D)^2) =
      (1/6:ℂ) • ((A^2-C^2)+(B^2-D^2)) -
        (1/9:ℂ) • ((A-B)^2-(C-D)^2) by simp only [smul_add, smul_sub]; abel]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, norm_div, norm_one, Complex.norm_ofNat]
  have hS := (norm_add_le (A^2-C^2) (B^2-D^2)).trans (add_le_add hFirst hSecond)
  refine (add_le_add (mul_le_mul_of_nonneg_left hS (by norm_num))
    (mul_le_mul_of_nonneg_left hCross (by norm_num))).trans ?_
  nlinarith only [mul_nonneg hr he]

set_option maxHeartbeats 2400000 in
theorem exists_norm_crossoverSourceCompactNonlinearQuadratic_sub_le
    (k : ℕ) (hk : 0 < k) {qMax : ℝ} (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (l : ℕ) (q : ℝ), q ∈ Icc (0 : ℝ) qMax →
      ∀ (ξ : Fin (l+1) → Matrix (Fin k) (Fin k) ℂ) (r : ℝ), (∀ i, ‖ξ i‖ ≤ r) → r ≤ δ →
      let p := (finRotate (l+1)).symm
      let a := ginibreAngularIncrementWeight q
      let b := 1-a
      let ζ := ginibreCyclicIncrementTransfer p a b ξ
      let Y := ginibreCyclicLinearFilterInverse p a b (l+1) ζ
      ∀ i, ‖crossoverSourceAngularInverseQuadratic (ξ (p i)) (ξ i) -
        crossoverSourceAngularInverseQuadratic (Y (p i)) (Y i)‖ ≤ C * r^3 := by
  obtain ⟨B, δ, hB, hδ, hInv⟩ := exists_norm_crossoverCompactInverse_sub_quadratic_le
    (k := k) hk hqMax₀ hqMax
  let C := 2 * max 1 B * B
  refine ⟨C, δ, by unfold C; positivity, hδ, ?_⟩
  intro l q hq ξ r hξ hr p a b ζ Y i
  obtain ⟨hY, _, hDiff, _⟩ := hInv l q hq ξ r hξ hr
  have hR : 0 ≤ r := (norm_nonneg _).trans (hξ 0)
  have hA (j : Fin (l+1)) : ‖ξ j‖ ≤ max 1 B * r := by
    exact (hξ j).trans ((mul_le_mul_of_nonneg_right (le_max_left 1 B) hR).trans_eq' (one_mul _))
  have hY' (j : Fin (l+1)) : ‖Y j‖ ≤ max 1 B * r :=
    (hY j).trans (mul_le_mul_of_nonneg_right (le_max_right 1 B) hR)
  exact (norm_crossoverSourceAngularInverseQuadratic_sub_le _ _ _ _
    (mul_nonneg (zero_le_one.trans (le_max_left 1 B)) hR) (by positivity)
    (hA _) (hA _) (hY' _) (hY' _) (hDiff _) (hDiff _)).trans_eq (by unfold C; ring)

set_option maxHeartbeats 2700000 in
theorem crossoverSourceCompactAdjacentScore_physical {J : Type*} {t : ℝ} (ht : 0 < t)
    (p : J → J) (a b : ℝ) (L : ℕ) (ζ : G → M) (hζ : ∀ u, (ζ u).IsHermitian)
    (x : J → G) (i j : J) :
    let Y := ginibreCyclicLinearFilterInverse p a b L (crossoverCompactStandardizedLog ζ t ∘ x)
    let X := ginibreCyclicLinearFilterInverse p a b L (ζ ∘ x)
    t • Matrix.of (crossoverSourceCompactAdjacentScore k (Y i, Y j)) =
      crossoverSourceAngularInverseQuadratic (X i) (X j) := by
  intro Y X
  let P := crossoverCompactFrobeniusCoordinates k
  have hMap (j : J) : Real.sqrt t • P (Y j) = X j := by
    simp only [X, Y, P, ginibreCyclicLinearFilterInverse, ginibreCyclicGeometricSum, map_smul, map_sum,
      Function.comp_apply]
    rw [smul_comm (Real.sqrt t)]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [smul_comm (Real.sqrt t), crossoverCompactFrobeniusCoordinates_standardizedLog_smul ht ζ hζ]
  change t • crossoverSourceAngularInverseQuadratic (P (Y i)) (P (Y j)) =
      crossoverSourceAngularInverseQuadratic (X i) (X j)
  rw [← hMap i, ← hMap j, crossoverSourceAngularInverseQuadratic_real_smul, Real.sq_sqrt ht.le]

end NHBandPoisson
