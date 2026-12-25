module

public import NHBandPoisson.UnitIntervalSineProduct

/-! The sine product with its first factor removed has a removable
value of one half at the first zero of sine. -/

@[expose] public noncomputable section

open Filter Function
open scoped Topology BigOperators

namespace NHBandPoisson

theorem tendsto_unitIntervalSineFrequency_shiftedReal_product {x : ℝ}
    (hx : 0 < x) (hxπ : x ≠ Real.pi) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1-x^2/(unitIntervalSineFrequency (k+1))^2))
      atTop (𝓝 ((Real.sin x/x)/(1-x^2/Real.pi^2))) := by
  let C (k : ℕ) := 1-x^2/(unitIntervalSineFrequency k)^2
  have hC : C 0 = 1-x^2/Real.pi^2 := by
    simp [C,unitIntervalSineFrequency]
  have hC₀ : C 0 ≠ 0 := by
    rw [hC,sub_ne_zero]
    intro he
    have hSq : x^2 = Real.pi^2 :=
      (div_eq_iff (pow_ne_zero _ Real.pi_ne_zero)).mp he.symm |>.trans (one_mul _)
    exact hxπ ((sq_eq_sq₀ hx.le Real.pi_pos.le).mp hSq)
  have h := (tendsto_unitIntervalSineFrequency_real_product x hx).comp (tendsto_add_atTop_nat 1)
  have h' : Tendsto (fun n : ℕ ↦ (∏ k ∈ Finset.range (n+1), C k)/C 0)
      atTop (𝓝 ((Real.sin x/x)/(C 0))) := h.div_const _
  rw [hC] at h'
  refine h'.congr fun n ↦ ?_
  rw [← hC]
  change (∏ k ∈ Finset.range (n+1), C k)/C 0 =
    ∏ k ∈ Finset.range n, C (k+1)
  rw [Nat.add_comm n 1,Finset.prod_range_add,Finset.prod_range_one]
  field_simp [hC₀]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]

theorem prod_unitIntervalSineFrequency_shifted_at_pi (n : ℕ) :
    (∏ k ∈ Finset.range n, (1-Real.pi^2/(unitIntervalSineFrequency (k+1))^2)) =
      ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
  have hFactor (k : ℕ) :
      1-Real.pi^2/(unitIntervalSineFrequency (k+1))^2 = 1-1/((k:ℝ)+2)^2 := by
    unfold unitIntervalSineFrequency
    push_cast
    have hk : (k:ℝ)+1+1 ≠ 0 := by positivity
    have hk' : (k:ℝ)+2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero,hk,hk']
    ring
  simp_rw [hFactor]
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hn₁ : (n:ℝ)+1 ≠ 0 := by positivity
    have hn₂ : (n:ℝ)+2 ≠ 0 := by positivity
    have hn₂' : (n:ℝ)+1+1 ≠ 0 := by positivity
    rw [Finset.prod_range_succ,ih]
    push_cast
    field_simp [hn₁,hn₂,hn₂']
    ring

theorem tendsto_unitIntervalSineFrequency_shiftedProduct_at_pi :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1-Real.pi^2/(unitIntervalSineFrequency (k+1))^2))
      atTop (𝓝 (1/2:ℝ)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_add 1).div_const 2
  norm_num at h'
  refine h'.congr fun n ↦ ?_
  rw [prod_unitIntervalSineFrequency_shifted_at_pi]
  field_simp [show (n:ℝ)+1 ≠ 0 by positivity]
  ring

end NHBandPoisson
