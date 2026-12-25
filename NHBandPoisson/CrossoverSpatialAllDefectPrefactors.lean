module

public import NHBandPoisson.CrossoverPhysicalSpatialAllDefectBound

/-! The polynomial prefactor separates over positive, radial and
angular failures after paying their fixed cardinality costs. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem crossoverAllDefectPrefactors_le {I : Type*} {h H C r : ℝ}
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hr : 0 ≤ r) (hH : h*Real.exp C ≤ H)
    {p : ℕ} (hp : 1 ≤ p) (m : ℕ) (S A : Finset I) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) :
    h^(p*(m+S.card+A.card)) * (∏ i∈S, (1+u i)^p) *
      Real.exp (C*((S.card:ℝ)+A.card)) ≤
      h^(p*m)*(∏ i∈S, (H*(1+u i))^p)*((H*(2+r))^p)^A.card := by
  have hE : 1 ≤ Real.exp C := Real.one_le_exp_iff.mpr hC
  have hH₀ : 0 ≤ H := (mul_nonneg hh (Real.exp_nonneg _)).trans hH
  let b := h^p*Real.exp C
  have hb : 0 ≤ b := by unfold b; positivity
  have hbH : b ≤ H^p := by
    calc
      _ ≤ h^p*(Real.exp C)^p := mul_le_mul_of_nonneg_left (le_self_pow₀ hE (by omega)) (by positivity)
      _ = (h*Real.exp C)^p := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hH _
  have hRw : b^S.card*(∏ i∈S, (1+u i)^p) ≤ ∏ i∈S, (H*(1+u i))^p := by
    rw [← Finset.prod_const b,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro i _
      exact mul_nonneg hb (pow_nonneg (by linarith only [hu i]) _)
    · intro i _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hbH (pow_nonneg (by linarith only [hu i]) _)
  have hAw : b^A.card ≤ ((H*(2+r))^p)^A.card := by
    apply pow_le_pow_left₀ hb
    refine hbH.trans (pow_le_pow_left₀ hH₀ ?_ _)
    exact le_mul_of_one_le_right hH₀ (by linarith only [hr])
  have hSplit :
      h^(p*(m+S.card+A.card))*(∏ i∈S, (1+u i)^p)*Real.exp (C*((S.card:ℝ)+A.card)) =
        h^(p*m)*(b^S.card*(∏ i∈S, (1+u i)^p))*b^A.card := by
    unfold b
    rw [mul_add, mul_add, pow_add, pow_add, mul_pow, mul_pow, mul_add, Real.exp_add,
      mul_comm C (S.card:ℝ),mul_comm C (A.card:ℝ),Real.exp_nat_mul,Real.exp_nat_mul,
      pow_mul h p S.card,pow_mul h p A.card]
    ac_rfl
  rw [hSplit]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hRw (by positivity)) hAw (by positivity) (by
    refine mul_nonneg (by positivity) (Finset.prod_nonneg ?_)
    intro i _
    exact pow_nonneg (mul_nonneg hH₀ (by linarith only [hu i])) _)

end NHBandPoisson
