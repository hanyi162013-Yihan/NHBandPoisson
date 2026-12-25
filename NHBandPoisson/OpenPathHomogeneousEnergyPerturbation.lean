module

public import NHBandPoisson.OpenKernelHomogeneousDensity
public import NHBandPoisson.OpenPathCompensatedCubicError

/-! The change in homogeneous spectral radius leaves only a linear
boundary term and a locally quadratic energy perturbation. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem openPathPotential_homogeneous_affine {n : ℕ} (q : ℝ) (y : Fin n → ℝ) :
    openPathPotential (fun _ ↦ q) y =
      (1 - q) * openPathPotential (fun _ ↦ 0) y + q * openPathPotential (fun _ ↦ 1) y := by
  unfold openPathPotential
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold ratioEnergy
  ring

theorem openPathCompensatedEnergy_homogeneous_affine {n : ℕ} (q : ℝ) (y : Fin (n + 1) → ℝ) :
    openPathCompensatedEnergy q q y = (1 - q) * openPathCompensatedEnergy 0 0 y +
      q * openPathCompensatedEnergy 1 1 y := by
  have he (r : ℝ) : openPathCompensatedEnergy r r y =
      openPathPotential (fun _ ↦ r) y - openPathPotential (fun _ ↦ r) (0 : Fin (n + 1) → ℝ) -
        ((2 - 5 * r) / 12) * (y 0 - y (Fin.last n)) := by
    linarith only [openPathPotential_sub_zero_eq_compensated_add_boundary r y]
  rw [he q, he 0, he 1]
  rw [openPathPotential_homogeneous_affine q y, openPathPotential_homogeneous_affine q (0 : Fin (n + 1) → ℝ)]
  ring

theorem abs_openPathFlatPrecision_quadratic_le {q : ℝ} (hq : q ∈ Icc 0 1)
    {n : ℕ} (x : Fin (n + 1) → ℝ) :
    |x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)| ≤ 2 * ∑ i, x i ^ 2 := by
  let S := ∑ i, x i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hFirst : x 0 ^ 2 ≤ S := Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  have hLast : x (Fin.last n) ^ 2 ≤ S := Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hEnds : x 0 ^ 2 + x (Fin.last n) ^ 2 ≤ 2 * S := by linarith only [hFirst, hLast]
  have hEnds₀ : 0 ≤ x 0 ^ 2 + x (Fin.last n) ^ 2 := by positivity
  have hDelta := sum_sq_openIncrementDifferenceMatrix_le n x
  have hDelta₀ : 0 ≤ ∑ i, ((openIncrementDifferenceMatrix n *ᵥ x) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA : |2 * (1 - q) / 3| ≤ 2 / 3 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hB : |(2 * q - 1) / 9| ≤ 1 / 9 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hC : |(4 * q - 1) / 12| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
  let U := (2 * (1 - q) / 3) * S
  let V := ((2 * q - 1) / 9) * ∑ i, ((openIncrementDifferenceMatrix n *ᵥ x) i) ^ 2
  let E := ((4 * q - 1) / 12) * (x 0 ^ 2 + x (Fin.last n) ^ 2)
  have hU : |U| ≤ (2 / 3) * S := by
    unfold U
    rw [abs_mul, abs_of_nonneg hS]
    exact mul_le_mul_of_nonneg_right hA hS
  have hV : |V| ≤ (1 / 9) * (4 * S) := by
    unfold V
    rw [abs_mul, abs_of_nonneg hDelta₀]
    exact mul_le_mul hB hDelta hDelta₀ (by norm_num)
  have hE : |E| ≤ (1 / 4) * (2 * S) := by
    unfold E
    rw [abs_mul, abs_of_nonneg hEnds₀]
    exact mul_le_mul hC hEnds hEnds₀ (by norm_num)
  rw [openPathFlatPrecision_dotProduct, quadraticOpenBulkPrecision_dotProduct]
  change |U + V + E| ≤ 2 * S
  calc
    _ ≤ (|U| + |V|) + |E| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (2 / 3) * S + (1 / 9) * (4 * S) + (1 / 4) * (2 * S) :=
      add_le_add (add_le_add hU hV) hE
    _ ≤ _ := by linarith only [hS]

theorem exists_abs_openPathCompensatedEnergy_homogeneous_sub_le :
    ∃ C > (0 : ℝ), ∀ (q r : ℝ) {n : ℕ} (y : Fin (n + 1) → ℝ), (∀ i, |y i| ≤ 1) →
      |openPathCompensatedEnergy q q y - openPathCompensatedEnergy r r y| ≤
        C * |q - r| * ∑ i, y i ^ 2 := by
  obtain ⟨A, hA, hCubic⟩ := exists_openPathCompensatedEnergy_cubic_error_sumSquares
  refine ⟨2 * (1 + A), by positivity, ?_⟩
  intro q r n y hy
  let S := ∑ i, y i ^ 2
  have hBound (u : ℝ) (hu : u ∈ Icc 0 1) : |openPathCompensatedEnergy u u y| ≤ (1 + A) * S := by
    have h := hCubic u u 1 hu hu (by norm_num) le_rfl y hy
    have hPrecision := abs_openPathFlatPrecision_quadratic_le hu y
    calc
      _ ≤ |openPathCompensatedEnergy u u y - (y ⬝ᵥ (openPathFlatPrecision u n *ᵥ y)) / 2| +
          |(y ⬝ᵥ (openPathFlatPrecision u n *ᵥ y)) / 2| := by
        simpa only [sub_add_cancel] using abs_add_le
          (openPathCompensatedEnergy u u y - (y ⬝ᵥ (openPathFlatPrecision u n *ᵥ y)) / 2)
          ((y ⬝ᵥ (openPathFlatPrecision u n *ᵥ y)) / 2)
      _ ≤ A * 1 * S + (2 * S) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add h (div_le_div_of_nonneg_right hPrecision (by norm_num))
      _ = _ := by ring
  rw [openPathCompensatedEnergy_homogeneous_affine q, openPathCompensatedEnergy_homogeneous_affine r]
  rw [show (1 - q) * openPathCompensatedEnergy 0 0 y + q * openPathCompensatedEnergy 1 1 y -
      ((1 - r) * openPathCompensatedEnergy 0 0 y + r * openPathCompensatedEnergy 1 1 y) =
      (q - r) * (openPathCompensatedEnergy 1 1 y - openPathCompensatedEnergy 0 0 y) by ring, abs_mul]
  calc
    _ ≤ |q - r| * (|openPathCompensatedEnergy 1 1 y| + |openPathCompensatedEnergy 0 0 y|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ ≤ |q - r| * ((1 + A) * S + (1 + A) * S) :=
      mul_le_mul_of_nonneg_left (add_le_add (hBound 1 (by norm_num)) (hBound 0 (by norm_num))) (abs_nonneg _)
    _ = _ := by ring

theorem openPathCompensatedEnergy_near_twoFifths_lower {n : ℕ} {q : ℝ}
    (hq : |q - 2 / 5| ≤ 1 / 16) (y : Fin (n + 1) → ℝ) :
    (3 / 4) * openPathCompensatedEnergy (2 / 5) (2 / 5) y ≤ openPathCompensatedEnergy q q y := by
  let r : ℝ := 2 / 5
  let E (q : ℝ) := openPathCompensatedEnergy q q y
  have hE (q : ℝ) : E q = (1 - q) * E 0 + q * E 1 :=
    openPathCompensatedEnergy_homogeneous_affine q y
  have hE₀ : 0 ≤ E 0 := (openPathCompensatedEnergy_nonneg_strict (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) y).1
  have hE₆ : 0 ≤ E (13 / 20) := (openPathCompensatedEnergy_nonneg_strict (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) y).1
  have hEr : 0 ≤ E r := (openPathCompensatedEnergy_nonneg_strict (by norm_num [r])
    (by norm_num [r]) (by norm_num [r]) (by norm_num [r]) y).1
  change (3 / 4) * E r ≤ E q
  rcases le_total q r with hq' | hq'
  · let a := (r - q) / r
    have ha₀ : 0 ≤ a := by unfold a; exact div_nonneg (sub_nonneg.mpr hq') (by norm_num [r])
    have ha : a ≤ 1 / 4 := by
      unfold a r
      have h := (abs_le.mp hq).1
      linarith only [h]
    have hEq : E q = (1 - a) * E r + a * E 0 := by
      rw [hE q, hE r]
      unfold a r
      ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_right (by linarith only [ha]) hEr).trans
      (le_add_of_nonneg_right (mul_nonneg ha₀ hE₀))
  · let a := 4 * (q - r)
    have ha₀ : 0 ≤ a := mul_nonneg (by norm_num) (sub_nonneg.mpr hq')
    have ha : a ≤ 1 / 4 := by unfold a r; linarith only [(abs_le.mp hq).2]
    have hEq : E q = (1 - a) * E r + a * E (13 / 20) := by
      rw [hE q, hE r, hE (13 / 20)]
      unfold a r
      ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_right (by linarith only [ha]) hEr).trans
      (le_add_of_nonneg_right (mul_nonneg ha₀ hE₆))

end NHBandPoisson
