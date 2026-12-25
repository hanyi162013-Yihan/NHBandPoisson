module

public import NHBandPoisson.RealGaussianQuadratureReciprocalMinimum
public import Mathlib.Algebra.Polynomial.BigOperators

/-! A polynomial vanishing at the first support points gives a sharper
reciprocal defect bound for a decreasing discrete support. -/

@[expose] public noncomputable section

open Function Polynomial Set

namespace NHBandPoisson.RealPositiveGaussianQuadrature

set_option maxHeartbeats 4100000 in
theorem reciprocal_defect_le_discrete_support_product {x w : ℕ → ℝ} {U z : ℝ}
    (hx : ∀ k, x k ∈ Ioo (0:ℝ) U) (hAnti : StrictAnti x) (hw : Summable w)
    (hw₀ : ∀ k, 0 < w k) {d : ℕ} (hd : 0 < d)
    (Q : RealPositiveGaussianQuadrature (weightedPolynomialMoment
      (fun k ↦ ⟨(hx k).1.le,(hx k).2.le⟩) hw) 0 U d)
    (hz : z ≤ 0) (hS : Summable (fun k ↦ w k/(x k-z))) :
    ((∑' k, w k/(x k-z))-(∑ t ∈ Q.nodes, Q.weight t/(t-z))) ≤
      (∑' k, w (k+d)/(x (k+d)-z))*(∏ j ∈ Finset.range d, x j/(x j-z))^2 := by
  let f (j : ℕ) : ℝ[X] := C (x j-z)⁻¹*(C (x j)-X)
  let P : ℝ[X] := ∏ j ∈ Finset.range d, f j
  let V := ∏ j ∈ Finset.range d, x j/(x j-z)
  have hD (j : ℕ) : 0 < x j-z := sub_pos.mpr (hz.trans_lt (hx j).1)
  have hF (j : ℕ) : (f j).natDegree ≤ 1 := by
    unfold f
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_sub_le_of_le (show (C (x j)).natDegree ≤ 1 by simp)
      (show (X:ℝ[X]).natDegree ≤ 1 by simp)
  have hp : P.natDegree ≤ d := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range d, (1:ℕ) := Finset.sum_le_sum fun j _ ↦ hF j
      _ = d := by simp
  have hEval (t : ℝ) : P.eval t = ∏ j ∈ Finset.range d, (x j-t)/(x j-z) := by
    unfold P
    rw [eval_prod]
    apply Finset.prod_congr rfl
    intro j _
    unfold f
    simp only [eval_mul,eval_C,eval_sub,eval_X]
    rw [← div_eq_inv_mul]
  have hpz : P.eval z = 1 := by
    rw [hEval]
    exact Finset.prod_eq_one fun j _ ↦ div_self (hD j).ne'
  have hZero (k : ℕ) (hk : k < d) : P.eval (x k) = 0 := by
    rw [hEval]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp)
  have hP (k : ℕ) : 0 ≤ P.eval (x (k+d)) ∧ P.eval (x (k+d)) ≤ V := by
    rw [hEval]
    have hComp (j : ℕ) (hj : j ∈ Finset.range d) :
        0 ≤ (x j-x (k+d))/(x j-z) ∧ (x j-x (k+d))/(x j-z) ≤ x j/(x j-z) := by
      have hJ := Finset.mem_range.mp hj
      have hK : j ≤ k+d := by omega
      exact ⟨div_nonneg (sub_nonneg.mpr (hAnti.antitone hK)) (hD j).le,
        div_le_div_of_nonneg_right (sub_le_self _ (hx (k+d)).1.le) (hD j).le⟩
    exact ⟨Finset.prod_nonneg fun j hj ↦ (hComp j hj).1,
      Finset.prod_le_prod₀ (fun j hj ↦ (hComp j hj).1) (fun j hj ↦ (hComp j hj).2)⟩
  have hMin := (normalized_nodal_minimizes_reciprocal_square hx hw hw₀ hAnti.injective hd Q hz hS hp hpz).1
  let E (k : ℕ) := w k/(x k-z)*(P.eval (x k))^2
  have hES : Summable E := by
    have h := summable_weighted_polynomial_eval (fun k ↦ ⟨(hx k).1.le,(hx k).2.le⟩) hS (P^2)
    simpa only [eval_pow,E] using h
  have hFin : ∑ k ∈ Finset.range d, E k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [E,hZero k (Finset.mem_range.mp hk),zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  have hShift : (∑' k, E k) = ∑' k, E (k+d) := by
    rw [← hES.sum_add_tsum_nat_add d,hFin,zero_add]
  have hInj : Injective (fun k : ℕ ↦ k+d) := fun _ _ h ↦ Nat.add_right_cancel h
  have hBound (k : ℕ) : E (k+d) ≤ w (k+d)/(x (k+d)-z)*V^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hP k).1 (hP k).2 2)
      (div_nonneg (hw₀ (k+d)).le (hD (k+d)).le)
  rw [reciprocal_defect_eq_normalizedNodal_square hx hw hd Q hz hS]
  apply hMin.trans
  change (∑' k, E k) ≤ _
  rw [hShift,← tsum_mul_right]
  exact (hES.comp_injective hInj).tsum_le_tsum hBound ((hS.comp_injective hInj).mul_right _)

end NHBandPoisson.RealPositiveGaussianQuadrature
