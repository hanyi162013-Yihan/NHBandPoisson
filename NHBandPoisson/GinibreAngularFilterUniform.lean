module

public import NHBandPoisson.GinibreAngularLinearFilter
public import Mathlib.Topology.Order.Compact
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.Ring.Fin

/-! The cyclic linear filter has a uniformly geometric inverse on compact bulk intervals. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Fin.NatCast

namespace NHBandPoisson

theorem exists_ginibreAngularIncrementWeight_uniform_ratio {qMax : ℝ}
    (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ η ∈ Ico (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) qMax,
      |(-ginibreAngularIncrementWeight q/(1-ginibreAngularIncrementWeight q))| ≤ η := by
  let f (q : ℝ) := |(-ginibreAngularIncrementWeight q/(1-ginibreAngularIncrementWeight q))|
  have hw : ContinuousOn ginibreAngularIncrementWeight (Icc (0:ℝ) qMax) := by
    unfold ginibreAngularIncrementWeight
    apply ContinuousOn.div_const
    apply continuousOn_const.sub
    apply Real.continuous_sqrt.comp_continuousOn
    refine (continuous_const.add continuous_id).continuousOn.div ?_ ?_
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    · intro x hx
      exact mul_ne_zero (by norm_num) (sub_pos.mpr (hx.2.trans_lt hqMax)).ne'
  have hf : ContinuousOn f (Icc (0:ℝ) qMax) := by
    apply ContinuousOn.abs
    refine hw.neg.div (continuousOn_const.sub hw) ?_
    intro q hq
    have h := (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax)).1
    exact (show 0 < 1-ginibreAngularIncrementWeight q by linarith).ne'
  obtain ⟨q,hq,hq'⟩ := isCompact_Icc.exists_isMaxOn ⟨0,⟨le_rfl,hqMax₀⟩⟩ hf
  exact ⟨f q,⟨abs_nonneg _,(ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax)).2⟩,
    fun q hq ↦ hq' hq⟩

theorem ginibreFinRotateSymm_iterate_cycle (l : ℕ) (i : Fin (l+1)) :
    ((finRotate (l+1)).symm^[l+1]) i = i := by
  have h (n : ℕ) (j : Fin (l+1)) : ((finRotate (l+1)).symm^[n]) j = j-(n:Fin (l+1)) := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply,ih,finRotate_symm_apply,Nat.cast_succ,sub_sub]
      exact congrArg (fun t : Fin (l+1) ↦ j-t) (add_comm _ _)
  rw [h,show (((l+1:ℕ):Fin (l+1))) = 0 by
    apply Fin.ext
    simp,sub_zero]

section Norm

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_ginibreCyclicLinearFilterInverse_uniform_le
    (prev : J → J) (β₀ β₁ : ℝ) (N : ℕ) (hN : 0 < N)
    {η : ℝ} (hη' : η < 1) (hβ : 1/2 ≤ β₁) (hRatio : |(-β₀/β₁)| ≤ η)
    (y : J → E) (i : J) :
    ‖ginibreCyclicLinearFilterInverse prev β₀ β₁ N y i‖ ≤
      (2/(1-η))*∑ j ∈ Finset.range N, η^j*‖y (prev^[j] i)‖ := by
  let a := -β₀/β₁
  let d := β₁*(1-a^N)
  have hη₀ : 0 < 1-η := sub_pos.mpr hη'
  have hAbs : |a^N| ≤ η := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [abs_pow,pow_succ]
    exact (mul_le_of_le_one_left (abs_nonneg a)
      (pow_le_one₀ (abs_nonneg a) (hRatio.trans hη'.le))).trans hRatio
  have hA : 1-η ≤ 1-a^N := by linarith only [(le_abs_self (a^N)).trans hAbs]
  have hd : (1-η)/2 ≤ d := by
    calc
      _ = (1/2)*(1-η) := by ring
      _ ≤ β₁*(1-a^N) := mul_le_mul hβ hA hη₀.le (by linarith)
  have hd₀ : 0 < d := (by positivity : 0 < (1-η)/2).trans_le hd
  have hD : |d⁻¹| ≤ 2/(1-η) := by
    rw [abs_of_pos (inv_pos.mpr hd₀)]
    have h := one_div_le_one_div_of_le (by positivity : 0 < (1-η)/2) hd
    simpa only [one_div,inv_div] using h
  have h := norm_ginibreCyclicLinearFilterInverse_le prev β₀ β₁ N y i
  change ‖ginibreCyclicLinearFilterInverse prev β₀ β₁ N y i‖ ≤
    |d⁻¹| * ∑ j ∈ Finset.range N, |a|^j*‖y (prev^[j] i)‖ at h
  refine h.trans (mul_le_mul hD ?_ (by positivity) (by positivity))
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hRatio _) (norm_nonneg _)

end Norm

end NHBandPoisson
