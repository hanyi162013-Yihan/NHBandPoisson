module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadrature

/-! A reciprocal test has a strictly positive defect for every
positive argument, with a squared orthogonal-polynomial representation. -/

@[expose] public noncomputable section

open Function Polynomial Set

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyGammaQuadratureResolventDefect (N : ℕ) {d : ℕ} (hd : 0 < d) (b : ℝ) : ℝ :=
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  (∑' k : ℕ, (poissonSwitchBridgeSineVariance (N+k))^2/(1+b*poissonSwitchBridgeSineVariance (N+k)))-
    ∑ t ∈ Q.nodes, Q.weight t/(1+b*t)

set_option maxHeartbeats 3900000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_eq (N : ℕ) {d : ℕ}
    (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) :
    let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
    let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
    let D := ∏ t ∈ Q.nodes, (1+b*t)
    poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b =
      b^(2*d)/D^2*(∑' k : ℕ, (x k)^2*(Q.nodal.eval (x k))^2/(1+b*x k)) := by
  intro Q x D
  by_cases hb₀ : b = 0
  · have h := poissonSwitchBridgeEnergyGammaQuadrature_moments N hd (j:=0) (by omega)
    change (∑ t ∈ Q.nodes, Q.weight t*t^0) = _ at h
    simp only [pow_zero,mul_one] at h
    change ((∑' k : ℕ, (x k)^2/(1+b*x k))-(∑ t ∈ Q.nodes, Q.weight t/(1+b*t))) = _
    simp only [hb₀,zero_mul,add_zero,div_one,zero_pow (show (2*d:ℕ) ≠ 0 by omega),zero_div]
    change ((∑' k : ℕ, (x k)^2)-∑ t ∈ Q.nodes, Q.weight t) = 0
    rw [h]
    exact sub_self _
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb₀)
  let z := -b⁻¹
  let p := Q.nodal
  let w (k : ℕ) := (x k)^2
  let P (y : ℝ) := 1+b*y
  have hX (k : ℕ) : 0 < x k := poissonSwitchBridgeSineVariance_pos (N+k)
  have hx (k : ℕ) : x k ∈ Ioo (0:ℝ) (2*poissonSwitchBridgeSineVariance N) := by
    have h := strictAnti_poissonSwitchBridgeSineVariance.antitone (Nat.le_add_right N k)
    exact ⟨hX k,h.trans_lt (by linarith [poissonSwitchBridgeSineVariance_pos N])⟩
  have hW : Summable w := summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N
  have hD : 0 < D := by
    unfold D
    apply Finset.prod_pos
    intro y hy
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb (Q.nodes_mem y hy).1.le)
  have hDen (y : ℝ) : y-z = P y/b := by unfold z P; field_simp [hb₀]; ring
  have hMul (v y : ℝ) : v/(y-z) = b*(v/P y) := by rw [hDen,div_div_eq_mul_div]; ring
  have hDen₁ (k : ℕ) : 1 ≤ P (x k) := le_add_of_nonneg_right (mul_nonneg hb (hX k).le)
  have hDenPos (k : ℕ) : 0 < P (x k) := zero_lt_one.trans_le (hDen₁ k)
  have hI : Summable (fun k ↦ w k/(x k-z)) := by
    simp_rw [hMul]
    apply Summable.mul_left
    refine hW.of_nonneg_of_le (fun k ↦ div_nonneg (sq_nonneg _) (hDenPos k).le) (fun k ↦ ?_)
    exact div_le_self (sq_nonneg _) (hDen₁ k)
  have hZ : z ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr hb)
  obtain ⟨_,hEq⟩ := RealPositiveGaussianQuadrature.summable_and_reciprocal_defect_eq hx hW hd Q hZ hI
  have hPoly : (-b)^d*p.eval z = D := by
    have he : p.eval z = ∏ t ∈ Q.nodes, (z-t) := Lagrange.eval_nodal
    have hConst : (-b)^d = ∏ _ ∈ Q.nodes, (-b) := by rw [Finset.prod_const,Q.nodes_card]
    rw [he,hConst,← Finset.prod_mul_distrib]
    unfold D
    apply Finset.prod_congr rfl
    intro t ht
    unfold z
    field_simp [hb₀]
    ring
  have hPow : ((-b)^d)^2 = b^(2*d) := by
    rw [← pow_mul,mul_comm d 2,pow_mul,neg_sq]
    rw [← pow_mul]
  have hSquare : (p.eval z)^2*b^(2*d) = D^2 := by
    rw [← hPow,mul_comm,← mul_pow,hPoly]
  have hTerm (k : ℕ) :
      w k*(p.eval (x k))^2/((p.eval z)^2*(x k-z)) =
        b*(b^(2*d)/D^2*(w k*(p.eval (x k))^2/P (x k))) := by
    have hPz : p.eval z ≠ 0 := Q.eval_nodal_ne_zero_of_le_left hZ
    have hs : (p.eval z)^2 = D^2/b^(2*d) :=
      (eq_div_iff (pow_ne_zero _ hb₀)).mpr hSquare
    rw [hDen,hs]
    field_simp [hb₀,hD.ne',(hDenPos k).ne'] <;> ring
  change (∑' k : ℕ, w k/(x k-z))-(∑ t ∈ Q.nodes, Q.weight t/(t-z)) =
    ∑' k : ℕ, w k*(p.eval (x k))^2/((p.eval z)^2*(x k-z)) at hEq
  simp_rw [hTerm,hMul,tsum_mul_left,← Finset.mul_sum,← mul_sub] at hEq
  exact mul_left_cancel₀ hb₀ hEq

set_option maxHeartbeats 2950000 in
theorem poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_pos (N : ℕ) {d : ℕ}
    (hd : 0 < d) {b : ℝ} (hb : 0 < b) :
    0 < poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd b := by
  rw [poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_eq N hd hb.le]
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let D := ∏ t ∈ Q.nodes, (1+b*t)
  let F (k : ℕ) := (x k)^2*(Q.nodal.eval (x k))^2/(1+b*x k)
  change 0 < b^(2*d)/D^2*(∑' k, F k)
  have hx₀ (k : ℕ) : 0 < x k := poissonSwitchBridgeSineVariance_pos _
  have hx (k : ℕ) : x k ∈ Icc (0:ℝ) (2*poissonSwitchBridgeSineVariance N) :=
    ⟨(hx₀ k).le,(strictAnti_poissonSwitchBridgeSineVariance.antitone (Nat.le_add_right N k)).trans
      (le_of_lt (by linarith [poissonSwitchBridgeSineVariance_pos N]))⟩
  have hD : 0 < D := by
    unfold D
    apply Finset.prod_pos
    intro t ht
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb.le (Q.nodes_mem t ht).1.le)
  have hW := summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N
  have hI := summable_weighted_polynomial_eval hx hW (Q.nodal*Q.nodal)
  have hB (k : ℕ) : 1 ≤ 1+b*x k := le_add_of_nonneg_right (mul_nonneg hb.le (hx₀ k).le)
  have hNonneg (k : ℕ) : 0 ≤ F k :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (zero_le_one.trans (hB k))
  have hS : Summable F := hI.of_nonneg_of_le hNonneg fun k ↦ by
    rw [eval_mul,← pow_two]
    exact div_le_self (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hB k)
  have hInj : Injective x := strictAnti_poissonSwitchBridgeSineVariance.injective.comp
    (fun _ _ h ↦ Nat.add_left_cancel h)
  obtain ⟨k,hk⟩ := exists_polynomial_eval_ne_zero_of_injective hInj Q.monic_nodal.ne_zero
  exact mul_pos (div_pos (pow_pos hb _) (sq_pos_of_pos hD))
    (hS.tsum_pos hNonneg k (div_pos (mul_pos (pow_pos (hx₀ k) _) (sq_pos_of_ne_zero hk))
      (zero_lt_one.trans_le (hB k))))

end NHBandPoisson.PlanarPoissonSample
