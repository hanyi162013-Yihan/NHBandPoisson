module

public import NHBandPoisson.CrossoverCenterMixedGaussianLag
public import NHBandPoisson.GinibreAngularFilterUniform

/-! The cyclic inverse filter preserves quadratic variation up to a
dimension-free factor from the geometric filter weights. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem sum_sq_norm_ginibreCyclicLinearFilterInverse_le
    {J E : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Equiv.Perm J) (a b : ℝ) (N : ℕ) (hN : 0<N) {r : ℝ}
    (hr₀ : 0≤r) (hr₁ : r<1) (hb : 1/2≤b) (ha : |(-a/b)|≤r) (u : J→E) :
    (∑ i, ‖ginibreCyclicLinearFilterInverse p a b N u i‖^2)≤
      (2/(1-r)^2)^2*(∑ i, ‖u i‖^2) := by
  let w (j : Fin N) := (2/(1-r))*r^j.val
  let z (i : J) := ‖u i‖
  have hw (j : Fin N) : 0≤w j := by unfold w; positivity
  have hRow (i : J) : ‖ginibreCyclicLinearFilterInverse p a b N u i‖≤
      ∑ j : Fin N, w j*z ((p^j.val) i) := by
    have h := norm_ginibreCyclicLinearFilterInverse_uniform_le p a b N hN hr₁ hb ha u i
    rw [Finset.mul_sum] at h
    rw [← Fin.sum_univ_eq_sum_range
      (fun j ↦ (2/(1-r))*(r^j*‖u ((p:J→J)^[j] i)‖)) N] at h
    simpa only [w,z,mul_assoc,Equiv.Perm.coe_pow] using h
  have hSum : (∑ j : Fin N, |w j|)≤2/(1-r)^2 := by
    have hAbs (j : Fin N) : |w j|=w j := abs_of_nonneg (hw j)
    simp only [hAbs]
    unfold w
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ r^j)]
    have hG : (∑ j ∈ Finset.range N, r^j)≤(1-r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr₀ hr₁]
      exact (summable_geometric_of_lt_one hr₀ hr₁).sum_le_tsum _ fun j _ ↦ pow_nonneg hr₀ j
    refine (mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv, mul_assoc, ← pow_two, inv_pow, ← div_eq_mul_inv]
  calc
    _ ≤ ∑ i, (∑ j : Fin N, w j*z ((p^j.val) i))^2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hRow i) 2
    _ ≤ (∑ j : Fin N, |w j|)^2*(∑ i, (z i)^2) :=
      sum_sq_crossoverWeightedPermutations_le w (fun j ↦ p^j.val) z
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hSum 2)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end NHBandPoisson
