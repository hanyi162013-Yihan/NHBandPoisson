module

public import PeriodicBands.MaximalColumnMinor
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Complex.Basic

/-! # A common capped weighted-minor choice for revised Theorems 4.5 and 8.2

The cap may be the full dimension or half the dimension. Maximization over
all coordinate tuples avoids a separate combinatorial choice of row and
column sets; positivity of the chosen determinant proves injectivity.
-/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

abbrev SquareMinorLabel (N : ℕ) :=
  (r : Fin (N + 1)) × ((Fin r.val → Fin N) × (Fin r.val → Fin N))

def emptySquareMinorLabel (N : ℕ) : SquareMinorLabel N :=
  ⟨⟨0, by omega⟩, (Fin.elim0, Fin.elim0)⟩

def squareMinorMatrix {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (a : SquareMinorLabel N) :
    Matrix (Fin a.1.val) (Fin a.1.val) ℂ := Q.submatrix a.2.1 a.2.2

def weightedSquareMinorScore {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (weight : ℝ)
    (a : SquareMinorLabel N) : ℝ := ‖(squareMinorMatrix Q a).det‖ / weight ^ a.1.val

theorem empty_square_minor_score {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (weight : ℝ) :
    weightedSquareMinorScore Q weight (emptySquareMinorLabel N) = 1 := by
  norm_num [weightedSquareMinorScore, squareMinorMatrix, emptySquareMinorLabel, Matrix.det_fin_zero]

theorem capped_weighted_minor_exists {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (weight : ℝ) (cap : ℕ) :
    ∃ a : SquareMinorLabel N, a.1.val ≤ cap ∧ 1 ≤ weightedSquareMinorScore Q weight a ∧
      ∀ b : SquareMinorLabel N, b.1.val ≤ cap →
        weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a := by
  classical
  let S := Finset.univ.filter (fun a : SquareMinorLabel N => a.1.val ≤ cap)
  have hEmpty : emptySquareMinorLabel N ∈ S := by simp [S, emptySquareMinorLabel]
  obtain ⟨a, ha, hMax⟩ := S.exists_max_image (weightedSquareMinorScore Q weight) ⟨_, hEmpty⟩
  refine ⟨a, (Finset.mem_filter.mp ha).2, ?_, ?_⟩
  · simpa only [empty_square_minor_score] using hMax (emptySquareMinorLabel N) hEmpty
  · intro b hb
    exact hMax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)

theorem weighted_minor_det_positive {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hweight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a) :
    0 < ‖(squareMinorMatrix Q a).det‖ := by
  have h := (le_div_iff₀ (pow_pos hweight a.1.val)).mp ha
  exact (pow_pos hweight a.1.val).trans_le (by simpa only [one_mul] using h)

theorem weighted_minor_coordinates_injective {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hweight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a) :
    Function.Injective a.2.1 ∧ Function.Injective a.2.2 := by
  have hDet : (squareMinorMatrix Q a).det ≠ 0 := norm_pos_iff.mp (weighted_minor_det_positive Q hweight a ha)
  constructor
  · intro i j hij
    by_contra hne
    apply hDet
    exact Matrix.det_zero_of_row_eq hne (by
      funext k
      simp only [squareMinorMatrix, Matrix.submatrix_apply, hij])
  · intro i j hij
    by_contra hne
    apply hDet
    exact Matrix.det_zero_of_column_eq hne (fun k => by simp only [squareMinorMatrix, Matrix.submatrix_apply, hij])

theorem weighted_minor_cross_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hweight : 0 < weight) (a b : SquareMinorLabel N)
    (hMax : weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    ‖(squareMinorMatrix Q b).det‖ * weight ^ a.1.val ≤
      ‖(squareMinorMatrix Q a).det‖ * weight ^ b.1.val := by
  exact (div_le_div_iff₀ (pow_pos hweight _) (pow_pos hweight _)).mp hMax

theorem weighted_minor_same_order_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hweight : 0 < weight) (a b : SquareMinorLabel N) (hOrder : b.1.val = a.1.val)
    (hMax : weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    ‖(squareMinorMatrix Q b).det‖ ≤ ‖(squareMinorMatrix Q a).det‖ := by
  have h := weighted_minor_cross_bound Q hweight a b hMax
  rw [congrArg (fun r : ℕ => weight ^ r) hOrder] at h
  exact (mul_le_mul_iff_left₀ (pow_pos hweight _)).mp h

end PeriodicBands
