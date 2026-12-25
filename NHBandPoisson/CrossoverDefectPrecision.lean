module

public import NHBandPoisson.CrossoverScalarAngularAction
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Gaussian completion for the mixed defect regions of Section 16.
Each removed coordinate receives a unit diagonal, and the retained
endpoints of damaged pairs keep their local quadratic penalty. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

private theorem crossoverScalarActionQuadratic_bounds {q δ : ℝ}
    (hq : 0 ≤ q) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1) (hbulk : q ≤ 1 - δ) (p x : ℝ) :
    δ / 18 * (p ^ 2 + x ^ 2) ≤ crossoverScalarActionQuadratic q p x ∧
      crossoverScalarActionQuadratic q p x ≤ (p ^ 2 + x ^ 2) / 6 := by
  have hA : |1 - 2 * q| ≤ 2 - q - δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hB : |1 - 2 * q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hPX : 2 * |p * x| ≤ p ^ 2 + x ^ 2 := by
    have h : 2 * |p * x| = |2 * (p * x)| := by
      rw [abs_mul (2 : ℝ) (p * x), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h]
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (p + x)], by nlinarith only [sq_nonneg (p - x)]⟩
  have hcross : |2 * ((1 - 2 * q) * (p * x))| ≤ |1 - 2 * q| * (p ^ 2 + x ^ 2) := by
    rw [show 2 * ((1 - 2 * q) * (p * x)) = (1 - 2 * q) * (2 * (p * x)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hPX (abs_nonneg _)
  have hl := neg_le_of_abs_le (hcross.trans
    (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ p ^ 2 + x ^ 2)))
  have hu := le_of_abs_le (hcross.trans
    (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ p ^ 2 + x ^ 2)))
  have hqpx := mul_nonneg hq (by positivity : 0 ≤ p ^ 2 + x ^ 2)
  unfold crossoverScalarActionQuadratic
  constructor <;> nlinarith only [hl, hu, hqpx]

def crossoverPairPrecision {n : ℕ} (i j : Fin n) (a b d : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  single i i a + single j j b + single i j d + single j i d

theorem crossoverPairPrecision_form {n : ℕ}
    (i j : Fin n) (a b d : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (crossoverPairPrecision i j a b d) *ᵥ x =
      a * (x i) ^ 2 + b * (x j) ^ 2 + 2 * d * x i * x j := by
  simp only [crossoverPairPrecision, add_mulVec, dotProduct_add, single_mulVec_eq, dotProduct_smul,
    dotProduct_single, smul_eq_mul, mul_one]
  ring

def crossoverDefectEdgePrecision {n : ℕ} (q c : ℝ)
    (D : Finset (Fin n)) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  let j := (finRotate n).symm i
  if j ∈ D ∨ i ∈ D then
    crossoverPairPrecision j i (if j ∈ D then 1 / 2 else c / 2) (if i ∈ D then 1 / 2 else c / 2) 0
  else crossoverPairPrecision j i ((2 - q) / 18) ((2 - q) / 18) ((1 - 2 * q) / 18)

/-- Precision in full cyclic coordinates after restoring the defect coordinates
as independent unit Gaussians. -/
def crossoverDefectPrecision {n : ℕ} (q c : ℝ) (D : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, crossoverDefectEdgePrecision q c D i

theorem crossoverDefectPrecision_empty_form {n : ℕ} (q c : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (crossoverDefectPrecision q c ∅) *ᵥ x = quadraticRingEnergy q x := by
  rw [← sum_crossoverScalarActionQuadratic]
  simp only [crossoverDefectPrecision, sum_mulVec, dotProduct_sum, crossoverDefectEdgePrecision,
    Finset.notMem_empty, or_self, ↓reduceIte, crossoverPairPrecision_form]
  apply Finset.sum_congr rfl
  intro i _
  unfold crossoverScalarActionQuadratic
  ring

theorem crossoverDefectPrecision_form_bounds {n : ℕ} {q c δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1 - δ)
    (hc₁ : c ≤ 1) (D : Finset (Fin n)) (x : Fin n → ℝ) :
    min (δ / 9) c * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ (crossoverDefectPrecision q c D) *ᵥ x ∧
      x ⬝ᵥ (crossoverDefectPrecision q c D) *ᵥ x ≤ ∑ i, (x i) ^ 2 := by
  let a := min (δ / 9) c
  have h₁ : a / 2 ≤ δ / 18 := by
    have h := min_le_left (δ / 9) c
    linarith only [h]
  have h₂ (i : Fin n) : a / 2 ≤ (if i ∈ D then 1 / 2 else c / 2 : ℝ) := by
    have h := min_le_right (δ / 9) c
    split <;> linarith only [h, hc₁]
  have h₃ (i : Fin n) : (if i ∈ D then 1 / 2 else c / 2 : ℝ) ≤ 1 / 2 := by
    split <;> linarith only [hc₁]
  have hEdge (i : Fin n) :
      let y := x ((finRotate n).symm i)
      a / 2 * (y ^ 2 + (x i) ^ 2) ≤ x ⬝ᵥ (crossoverDefectEdgePrecision q c D i) *ᵥ x ∧
        x ⬝ᵥ (crossoverDefectEdgePrecision q c D i) *ᵥ x ≤ (y ^ 2 + (x i) ^ 2) / 2 := by
    intro y
    dsimp only [crossoverDefectEdgePrecision]
    by_cases hPair : (finRotate n).symm i ∈ D ∨ i ∈ D
    · simp only [ite_eq_left hPair, crossoverPairPrecision_form, mul_zero, zero_mul, add_zero]
      constructor
      · rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (h₂ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (h₂ _) (sq_nonneg _))
      · exact (add_le_add (mul_le_mul_of_nonneg_right (h₃ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (h₃ _) (sq_nonneg _))).trans_eq
            (by change 1 / 2 * y ^ 2 + 1 / 2 * (x i) ^ 2 = _; ring)
    · rw [ite_eq_right hPair, crossoverPairPrecision_form]
      have he : (2 - q) / 18 * y ^ 2 + (2 - q) / 18 * (x i) ^ 2 +
          2 * ((1 - 2 * q) / 18) * y * x i = crossoverScalarActionQuadratic q y (x i) := by
        unfold crossoverScalarActionQuadratic
        ring
      change a / 2 * (y ^ 2 + (x i) ^ 2) ≤ _ ∧ _ ≤ (y ^ 2 + (x i) ^ 2) / 2
      rw [he]
      obtain ⟨hl, hu⟩ := crossoverScalarActionQuadratic_bounds hq hδ.le hδ₁ hbulk y (x i)
      exact ⟨(mul_le_mul_of_nonneg_right h₁ (by positivity)).trans hl,
        hu.trans (by nlinarith only [sq_nonneg y, sq_nonneg (x i)])⟩
  have hs : (∑ i : Fin n, ((x ((finRotate n).symm i)) ^ 2 + (x i) ^ 2)) =
      2 * ∑ i, (x i) ^ 2 := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate n).symm (fun i ↦ (x i) ^ 2), two_mul]
  simp only [crossoverDefectPrecision, sum_mulVec, dotProduct_sum]
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hEdge i).1
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hEdge i).2
  rw [← Finset.mul_sum, hs] at hl
  simp_rw [div_eq_mul_inv] at hu
  rw [← Finset.sum_mul, hs] at hu
  exact ⟨(le_of_eq (by ring : a * (∑ i, (x i) ^ 2) = a / 2 * (2 * ∑ i, (x i) ^ 2))).trans hl,
    hu.trans_eq (by ring)⟩

theorem isHermitian_crossoverDefectPrecision {n : ℕ} (q c : ℝ) (D : Finset (Fin n)) :
    (crossoverDefectPrecision q c D).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  change (crossoverDefectPrecision q c D)ᵀ = crossoverDefectPrecision q c D
  rw [crossoverDefectPrecision, transpose_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs (j k : Fin n) (a b d : ℝ) :
      (crossoverPairPrecision j k a b d)ᵀ = crossoverPairPrecision j k a b d := by
    simp only [crossoverPairPrecision, transpose_add, transpose_single]
    ac_rfl
  dsimp only [crossoverDefectEdgePrecision]
  split_ifs <;> apply hs

theorem posDef_crossoverDefectPrecision {n : ℕ} {q c δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1 - δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (D : Finset (Fin n)) :
    (crossoverDefectPrecision q c D).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_crossoverDefectPrecision q c D, fun x hx ↦ ?_⟩
  have hs : 0 < ∑ i, (x i) ^ 2 := by
    by_contra! h
    apply hx
    funext i
    have hi := (Finset.single_le_sum (f := fun j ↦ x j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans h
    change x i = 0
    nlinarith only [hi]
  exact (mul_pos (lt_min (by positivity) hc) hs).trans_le
    (crossoverDefectPrecision_form_bounds hq hδ hδ₁ hbulk hc₁ D x).1

/-- A damaged pair changes only its own two rows. A single defect can thus
change at most three rows of the full cyclic precision. -/
theorem crossoverDefectPrecision_rank_sub_le {n : ℕ} (q c : ℝ) (D : Finset (Fin n)) :
    (crossoverDefectPrecision q c D - crossoverDefectPrecision q c ∅).rank ≤ 3 * D.card := by
  let e := finRotate n
  let N := D ∪ D.map e.toEmbedding ∪ D.map e.symm.toEmbedding
  refine (rank_le_card_of_support_subset _ N ?_).trans ?_
  · rw [Function.support_subset_iff']
    intro i hi
    funext j
    have hiD : i ∉ D := fun h ↦ hi (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hip : e.symm i ∉ D := fun h ↦ hi (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e.symm i, h, e.apply_symm_apply i⟩)))
    have hin : e i ∉ D := fun h ↦ hi (Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨e i, h, e.symm_apply_apply i⟩))
    have hEdge (k : Fin n) : crossoverDefectEdgePrecision q c D k i j =
        crossoverDefectEdgePrecision q c ∅ k i j := by
      dsimp only [crossoverDefectEdgePrecision]
      simp only [Finset.notMem_empty, or_self, ↓reduceIte]
      by_cases hk : e.symm k ∈ D ∨ k ∈ D
      · rw [ite_eq_left hk]
        have h₁ : e.symm k ≠ i := by
          intro he
          have he' : k = e i := (e.apply_symm_apply k).symm.trans (congrArg e he)
          exact hk.elim (fun h ↦ hiD (he ▸ h)) (fun h ↦ hin (he' ▸ h))
        have h₂ : k ≠ i := by
          intro he
          subst k
          exact hk.elim hip hiD
        have hleft (u : Fin n) (b : ℝ) : single (e.symm k) u b i j = 0 :=
          single_apply_of_row_ne h₁ u j b
        have hright (u : Fin n) (b : ℝ) : single k u b i j = 0 :=
          single_apply_of_row_ne h₂ u j b
        change crossoverPairPrecision (e.symm k) k _ _ _ i j =
          crossoverPairPrecision (e.symm k) k _ _ _ i j
        simp only [crossoverPairPrecision, Matrix.add_apply, hleft, hright, add_zero]
      · rw [ite_eq_right hk]
    simp only [Matrix.row, Pi.zero_apply, Matrix.sub_apply, crossoverDefectPrecision,
      Matrix.sum_apply, hEdge, sub_self]
  · calc
      N.card ≤ (D ∪ D.map e.toEmbedding).card + (D.map e.symm.toEmbedding).card :=
        Finset.card_union_le _ _
      _ ≤ (D.card + (D.map e.toEmbedding).card) + (D.map e.symm.toEmbedding).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = 3 * D.card := by simp only [Finset.card_map]; ring

end NHBandPoisson
