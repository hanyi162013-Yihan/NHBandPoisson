module

public import NHBandPoisson.OpenPathCovariantRemainderTranslation

/-! Reflection preserves the precision quadratic form and its response
to a constant forcing, at every admissible squared radius. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem openPathFlatPrecision_quadratic_rev (q : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (fun i ↦ x i.rev) ⬝ᵥ (openPathFlatPrecision q n *ᵥ fun i ↦ x i.rev) =
      x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x) := by
  rw [openPathFlatPrecision_dotProduct, openPathFlatPrecision_dotProduct,
    quadraticOpenBulkPrecision_dotProduct, quadraticOpenBulkPrecision_dotProduct]
  have hSum : (∑ i : Fin (n + 1), (x i.rev) ^ 2) = ∑ i : Fin (n + 1), (x i) ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun i ↦ x i ^ 2)
  have hDiff : (∑ i, ((openIncrementDifferenceMatrix n *ᵥ fun j ↦ x j.rev) i) ^ 2) =
      ∑ i, ((openIncrementDifferenceMatrix n *ᵥ x) i) ^ 2 := by
    simp only [openIncrementDifferenceMatrix_mulVec, Fin.rev_succ, Fin.rev_castSucc]
    calc
      _ = ∑ i : Fin n, (x i.rev.succ - x i.rev.castSucc) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := Equiv.sum_comp Fin.revPerm (fun i ↦ (x i.succ - x i.castSucc) ^ 2)
  rw [hSum, hDiff, Fin.rev_zero, Fin.rev_last, add_comm ((x (Fin.last n)) ^ 2)]

theorem openPathFlatResponse_rev {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {n : ℕ} (i : Fin (n + 1)) :
    openPathFlatResponse q n i.rev = openPathFlatResponse q n i := by
  let H := openPathFlatPrecision q n
  let v := openPathFlatResponse q n
  let w : Fin (n + 1) → ℝ := (fun j ↦ v j.rev) - v
  let Q (x : Fin (n + 1) → ℝ) := x ⬝ᵥ (H *ᵥ x) / 2
  have hSum : (∑ j, w j) = 0 := by
    simp only [w, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [show (∑ j : Fin (n + 1), v j.rev) = ∑ j, v j from Equiv.sum_comp Fin.revPerm v, sub_self]
  have hAdd : w + (1 : ℝ) • v = fun j ↦ v j.rev := by unfold w; rw [one_smul, sub_add_cancel]
  have hv : Q v = (∑ j, v j) / 2 := by
    unfold Q H
    rw [openPathFlatResponse_mulVec hq hq' n]
    simp only [dotProduct, mul_one]
  have h := openPathFlatQuadratic_covariantShift_eq hq hq' w 1
  change Q (w + (1 : ℝ) • v) - Q w = 1 * (∑ i, w i) + 1 ^ 2 / 2 * ∑ i, v i at h
  rw [hAdd, show Q (fun j ↦ v j.rev) = Q v by unfold Q H; rw [openPathFlatPrecision_quadratic_rev], hv, hSum] at h
  have hw : Q w = 0 := by linarith only [h]
  have hA : 0 < 2 * (1 - q) / 9 := by positivity [sub_pos.mpr hq']
  have hB := openPathFlatPrecision_quadratic_ge hq hq'.le n w
  have hs : (∑ j, w j ^ 2) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right ?_ hA
    change _ ≤ w ⬝ᵥ (H *ᵥ w) at hB
    have he : w ⬝ᵥ (H *ᵥ w) = 2 * Q w := by unfold Q; ring
    rwa [he, hw, mul_zero] at hB
  have hi := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)).trans hs
  have h₀ : w i = 0 := by nlinarith only [hi]
  exact sub_eq_zero.mp h₀

end NHBandPoisson
