module

public import NHBandPoisson.GinibreRadialContourInverseWidth

/-! The exponential contour error absorbs the polynomial growth of
any fixed power of a block-mass mark. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem exists_ginibreRadial_scaled_marked_error_le_inverse_width
    (a b : ℕ) {σ C D : ℝ} (hσ : 0<σ) :
    ∃ η W₀ : ℝ,0<η ∧ 1≤W₀ ∧ ∀ (W : ℕ) (L : ℝ),1≤L → W₀≤(W:ℝ) → L/W≤η →
      ((W:ℝ)*L)^b*(((W:ℝ)*L)^a*Real.exp (-σ*(W:ℝ)+C*L+D*Real.sqrt ((W:ℝ)*L)))≤(W:ℝ)⁻¹ := by
  let k := a+b+1
  obtain ⟨η,W₀,hη,hW₀,H⟩ := exists_ginibreRadial_scaled_error_le_inverse_width
    k (C:=C) (D:=D) hσ
  refine ⟨η,W₀,hη,hW₀,?_⟩
  intro W L hL hW hRatio
  let N := (W:ℝ)*L
  have hN : 1≤N := by
    unfold N
    exact one_le_mul_of_one_le_of_one_le (hW₀.trans hW) hL
  have hk : b+a≤k*k := by
    have h₁ : 1≤k := by unfold k; omega
    exact (by unfold k; omega : b+a≤k).trans (by
      simpa only [mul_one] using Nat.mul_le_mul_left k h₁)
  change N^b*(N^a*Real.exp _)≤_
  rw [← mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN hk) (Real.exp_nonneg _)).trans
    (H W L hL hW hRatio)

end NHBandPoisson
