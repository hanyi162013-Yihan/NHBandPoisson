module

public import NHBandPoisson.OpenPathHomogeneousEnergyPerturbation
public import NHBandPoisson.OpenPathCompensatedRemainderLipschitz

/-! The local spectral perturbation has a Lipschitz constant proportional
to both the spectral change and the increment radius. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Matrix

namespace NHBandPoisson

private theorem abs_sq_sub_sq_le_two_mul {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |x ^ 2 - y ^ 2| ≤ (2 * R) * |x - y| := by
  rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le x y).trans ((add_le_add hx hy).trans_eq (by ring))) (abs_nonneg _)

theorem abs_openPathFlatPrecision_quadratic_sub_le {q R : ℝ} (hq : q ∈ Icc 0 1) (hR : 0 ≤ R)
    {n : ℕ} (x y : Fin (n + 1) → ℝ) (hx : ∀ i, |x i| ≤ R) (hy : ∀ i, |y i| ≤ R) :
    |(x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y))| ≤
      4 * R * ∑ i, |x i - y i| := by
  let S := ∑ i, |x i - y i|
  let D := openIncrementDifferenceMatrix n
  let a := 2 * (1 - q) / 3
  let b := (2 * q - 1) / 9
  let c := (4 * q - 1) / 12
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA : |a| ≤ 2 / 3 := abs_le.mpr ⟨by unfold a; linarith [hq.2], by unfold a; linarith [hq.1]⟩
  have hB : |b| ≤ 1 / 9 := abs_le.mpr ⟨by unfold b; linarith [hq.1], by unfold b; linarith [hq.2]⟩
  have hC : |c| ≤ 1 / 4 := abs_le.mpr ⟨by unfold c; linarith [hq.1], by unfold c; linarith [hq.2]⟩
  have hMain : |(∑ i, x i ^ 2) - (∑ i, y i ^ 2)| ≤ 2 * R * S := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ abs_sq_sub_sq_le_two_mul (hx i) (hy i))
  have hX (i : Fin n) : |(D *ᵥ x) i| ≤ 2 * R := by
    unfold D
    rw [openIncrementDifferenceMatrix_mulVec]
    exact (abs_sub _ _).trans ((add_le_add (hx i.succ) (hx i.castSucc)).trans_eq (by ring))
  have hY (i : Fin n) : |(D *ᵥ y) i| ≤ 2 * R := by
    unfold D
    rw [openIncrementDifferenceMatrix_mulVec]
    exact (abs_sub _ _).trans ((add_le_add (hy i.succ) (hy i.castSucc)).trans_eq (by ring))
  have hDx (i : Fin n) : |(D *ᵥ x) i - (D *ᵥ y) i| ≤ |x i.succ - y i.succ| + |x i.castSucc - y i.castSucc| := by
    unfold D
    rw [openIncrementDifferenceMatrix_mulVec, openIncrementDifferenceMatrix_mulVec]
    rw [show x i.succ - x i.castSucc - (y i.succ - y i.castSucc) =
      (x i.succ - y i.succ) - (x i.castSucc - y i.castSucc) by ring]
    exact abs_sub _ _
  have hS₁ : (∑ i : Fin n, |x i.succ - y i.succ|) ≤ S := by
    unfold S
    rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hS₂ : (∑ i : Fin n, |x i.castSucc - y i.castSucc|) ≤ S := by
    unfold S
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hDiff : |(∑ i, ((D *ᵥ x) i) ^ 2) - (∑ i, ((D *ᵥ y) i) ^ 2)| ≤ 8 * R * S := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin n, (2 * (2 * R)) * (|x i.succ - y i.succ| + |x i.castSucc - y i.castSucc|) :=
        Finset.sum_le_sum fun i _ ↦ (abs_sq_sub_sq_le_two_mul (hX i) (hY i)).trans
          (mul_le_mul_of_nonneg_left (hDx i) (by positivity))
      _ = (2 * (2 * R)) * ((∑ i : Fin n, |x i.succ - y i.succ|) + ∑ i : Fin n, |x i.castSucc - y i.castSucc|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (2 * (2 * R)) * (S + S) := mul_le_mul_of_nonneg_left (add_le_add hS₁ hS₂) (by positivity)
      _ = _ := by ring
  have hE (i : Fin (n + 1)) : |x i ^ 2 - y i ^ 2| ≤ 2 * R * S :=
    (abs_sq_sub_sq_le_two_mul (hx i) (hy i)).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j - y j)) (Finset.mem_univ i)) (by positivity))
  have hEnds : |(x 0 ^ 2 + x (Fin.last n) ^ 2) - (y 0 ^ 2 + y (Fin.last n) ^ 2)| ≤ 4 * R * S := by
    rw [show (x 0 ^ 2 + x (Fin.last n) ^ 2) - (y 0 ^ 2 + y (Fin.last n) ^ 2) =
      (x 0 ^ 2 - y 0 ^ 2) + (x (Fin.last n) ^ 2 - y (Fin.last n) ^ 2) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hE 0) (hE (Fin.last n))).trans_eq (by ring))
  rw [openPathFlatPrecision_dotProduct, openPathFlatPrecision_dotProduct,
    quadraticOpenBulkPrecision_dotProduct, quadraticOpenBulkPrecision_dotProduct]
  let Δ₁ := (∑ i, x i ^ 2) - (∑ i, y i ^ 2)
  let Δ₂ := (∑ i, ((D *ᵥ x) i) ^ 2) - (∑ i, ((D *ᵥ y) i) ^ 2)
  let Δ₃ := (x 0 ^ 2 + x (Fin.last n) ^ 2) - (y 0 ^ 2 + y (Fin.last n) ^ 2)
  rw [show (a * (∑ i, x i ^ 2) + b * (∑ i, ((D *ᵥ x) i) ^ 2) + c * (x 0 ^ 2 + x (Fin.last n) ^ 2)) -
      (a * (∑ i, y i ^ 2) + b * (∑ i, ((D *ᵥ y) i) ^ 2) + c * (y 0 ^ 2 + y (Fin.last n) ^ 2)) =
      (a * Δ₁ + b * Δ₂) + c * Δ₃ by unfold Δ₁ Δ₂ Δ₃; ring]
  have hLin₁ : |a * Δ₁| ≤ (2 / 3) * (2 * R * S) := by
    rw [abs_mul]
    exact mul_le_mul hA hMain (abs_nonneg _) (by norm_num)
  have hLin₂ : |b * Δ₂| ≤ (1 / 9) * (8 * R * S) := by
    rw [abs_mul]
    exact mul_le_mul hB hDiff (abs_nonneg _) (by norm_num)
  have hLin₃ : |c * Δ₃| ≤ (1 / 4) * (4 * R * S) := by
    rw [abs_mul]
    exact mul_le_mul hC hEnds (abs_nonneg _) (by norm_num)
  calc
    _ ≤ |a * Δ₁| + |b * Δ₂| + |c * Δ₃| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (2 / 3) * (2 * R * S) + (1 / 9) * (8 * R * S) + (1 / 4) * (4 * R * S) :=
      add_le_add (add_le_add hLin₁ hLin₂) hLin₃
    _ ≤ _ := by nlinarith only [mul_nonneg hR hS₀]

theorem exists_abs_openPathCompensatedEnergy_homogeneous_sub_lipschitz :
    ∃ C > (0 : ℝ), ∀ (q r : ℝ) {R : ℝ}, R ∈ Icc 0 1 →
      ∀ {n : ℕ} (x y : Fin (n + 1) → ℝ),
        (∀ i, |x i| ≤ R) → (∀ i, |y i| ≤ R) →
        |(openPathCompensatedEnergy q q x - openPathCompensatedEnergy r r x) -
          (openPathCompensatedEnergy q q y - openPathCompensatedEnergy r r y)| ≤
          C * |q - r| * R * ∑ i, |x i - y i| := by
  obtain ⟨A, hA, hL⟩ := exists_openPathCompensatedRemainder_lipschitz
  refine ⟨2 * (A + 2), by positivity, ?_⟩
  intro q r R hR n x y hx hy
  let S := ∑ i, |x i - y i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hU (w : ℝ) (hw : w ∈ Icc 0 1) :
      |openPathCompensatedEnergy w w x - openPathCompensatedEnergy w w y| ≤ (A + 2) * R * S := by
    have hL' := hL w w R hw hw hR x y hx hy
    have hQ := abs_openPathFlatPrecision_quadratic_sub_le hw hR.1 x y hx hy
    have hEq : openPathCompensatedEnergy w w x - openPathCompensatedEnergy w w y =
        (openPathCompensatedRemainder w w x - openPathCompensatedRemainder w w y) +
        ((x ⬝ᵥ (openPathFlatPrecision w n *ᵥ x)) - (y ⬝ᵥ (openPathFlatPrecision w n *ᵥ y))) / 2 := by
      unfold openPathCompensatedRemainder
      ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (add_le_add hL' (div_le_div_of_nonneg_right hQ (by norm_num))).trans ?_
    have h := mul_le_mul_of_nonneg_right hR.2 hR.1
    have h' : A * R ^ 2 * S ≤ A * R * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith only [h]) hA.le) hS
    linarith only [h']
  have hEq (z : Fin (n + 1) → ℝ) : openPathCompensatedEnergy q q z - openPathCompensatedEnergy r r z =
      (q - r) * (openPathCompensatedEnergy 1 1 z - openPathCompensatedEnergy 0 0 z) := by
    rw [openPathCompensatedEnergy_homogeneous_affine q, openPathCompensatedEnergy_homogeneous_affine r]
    ring
  rw [hEq, hEq, ← mul_sub, abs_mul]
  have hc : (openPathCompensatedEnergy 1 1 x - openPathCompensatedEnergy 0 0 x) -
        (openPathCompensatedEnergy 1 1 y - openPathCompensatedEnergy 0 0 y) =
      (openPathCompensatedEnergy 1 1 x - openPathCompensatedEnergy 1 1 y) -
        (openPathCompensatedEnergy 0 0 x - openPathCompensatedEnergy 0 0 y) := by ring
  rw [hc]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hU 1 (by norm_num)) (hU 0 (by norm_num))))
    (abs_nonneg _)).trans_eq (by ring)

end NHBandPoisson
