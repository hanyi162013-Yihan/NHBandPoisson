module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The combinatorial defect-set sum in Section 16 goes to zero
at every bounded band aspect ratio, with the polynomial and
square-root exponential prefactors retained. -/

@[expose] public noncomputable section

open Filter
open scoped Topology BigOperators

namespace NHBandPoisson

def crossoverDefectSetSum (L : ℕ) (x : ℝ) : ℝ :=
  ∑ D ∈ (Finset.univ : Finset (Fin L)).powerset.erase ∅, x^D.card

theorem crossoverDefectSetSum_eq (L : ℕ) (x : ℝ) :
    crossoverDefectSetSum L x=(1+x)^L-1 := by
  classical
  let s := (Finset.univ : Finset (Fin L)).powerset
  have hmem : (∅ : Finset (Fin L))∈s := Finset.empty_mem_powerset _
  have h := Finset.sum_erase_add s (fun d ↦ x^d.card) hmem
  change crossoverDefectSetSum L x+x^(∅ : Finset (Fin L)).card=∑ D ∈ s, x^D.card at h
  have hAll : (∑ D ∈ s, x^D.card)=(1+x)^L := by
    rw [show (∑ D ∈ s, x^D.card)=∑ i ∈ Finset.range (L+1), (L.choose i:ℝ)*x^i by
      simpa only [s,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (Finset.sum_powerset_apply_card (fun i ↦ x^i) (x:=(Finset.univ : Finset (Fin L))))]
    rw [add_comm (1:ℝ),add_pow]
    simp only [one_pow,mul_one,mul_comm]
  rw [hAll,Finset.card_empty,pow_zero] at h
  linarith

theorem crossoverDefectSetSum_nonneg (L : ℕ) {x : ℝ} (hx : 0≤x) :
    0≤crossoverDefectSetSum L x := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx _

theorem crossoverDefectSetSum_le_of_small (L : ℕ) {x : ℝ} (hx : 0≤x) (hL : (L:ℝ)*x≤1) :
    crossoverDefectSetSum L x≤2*(L:ℝ)*x := by
  rw [crossoverDefectSetSum_eq]
  have h₀ : 0≤(L:ℝ)*x := by positivity
  have h := Real.abs_exp_sub_one_le (x:=(L:ℝ)*x) (by rwa [abs_of_nonneg h₀])
  have hxPow : (1+x)^L≤Real.exp ((L:ℝ)*x) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith)
    linarith only [Real.add_one_le_exp x]
  rw [abs_of_nonneg h₀] at h
  exact (sub_le_sub_right hxPow 1).trans (((le_abs_self _).trans h).trans_eq (by ring))

private theorem tendsto_crossover_widthPow_exp_neg {c : ℝ} (hc : 0<c) (s : ℕ) :
    Tendsto (fun w : ℝ ↦ w^s*Real.exp (-c*w)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero s).comp
    (tendsto_id.const_mul_atTop hc)).const_mul (c⁻¹^s)
  have hEq (w : ℝ) : c⁻¹^s*((c*w)^s*Real.exp (-(c*w)))=w^s*Real.exp (-c*w) := by
    rw [← mul_assoc,← mul_pow,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul,neg_mul]
  simpa only [Function.comp_apply,id_eq,hEq,mul_zero] using h

set_option maxHeartbeats 3500000 in
theorem tendsto_crossoverDefectSetSum_weighted
    (W : ℕ → ℝ) (L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    {A B D c : ℝ} (hA : 0≤A) (hB : 0≤B) (hD : 0≤D) (hc : 0<c)
    (hL : ∀ᶠ n in atTop, (L n:ℝ)≤A*W n) (p s : ℕ) :
    Tendsto (fun n ↦ (W n)^p*Real.exp (B*Real.sqrt (W n))*
      crossoverDefectSetSum (L n) ((D*W n)^s*Real.exp (-c*W n))) atTop (𝓝 0) := by
  let x n := (D*W n)^s*Real.exp (-c*W n)
  have hHalf : Tendsto (fun n ↦ (D*W n)^s*Real.exp (-(c/2)*W n)) atTop (𝓝 0) := by
    have h := ((tendsto_crossover_widthPow_exp_neg (half_pos hc) s).comp hW).const_mul (D^s)
    simpa only [Function.comp_apply,mul_zero,mul_pow,mul_assoc] using h
  have hX : ∀ᶠ n in atTop, x n≤Real.exp (-(c/2)*W n) := by
    filter_upwards [hHalf.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    unfold x
    rw [show -c*W n=(-(c/2)*W n)+(-(c/2)*W n) by ring,Real.exp_add,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hn.le (Real.exp_nonneg _)).trans_eq (one_mul _)
  have hAX : Tendsto (fun n ↦ A*(W n*Real.exp (-(c/2)*W n))) atTop (𝓝 0) := by
    simpa only [pow_one,Function.comp_apply,mul_zero] using
      ((tendsto_crossover_widthPow_exp_neg (half_pos hc) 1).comp hW).const_mul A
  have hSqrt : ∀ᶠ n in atTop, B*Real.sqrt (W n)≤c/4*W n := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp hW).eventually_ge_atTop (4*B/c),
      hW.eventually_ge_atTop 0] with n hn hWn
    change 4*B/c≤Real.sqrt (W n) at hn
    have h := (mul_le_mul_of_nonneg_left hn (show 0≤c/4 by positivity))
    have he : (c/4)*(4*B/c)=B := by field_simp [hc.ne']
    rw [he] at h
    have hh := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (W n))
    simpa only [mul_assoc,Real.mul_self_sqrt hWn] using hh
  have hU : Tendsto (fun n ↦ (2*A)*((W n)^(p+1)*Real.exp (-(c/4)*W n))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_crossover_widthPow_exp_neg (by positivity : 0<c/4) (p+1)).comp hW).const_mul (2*A)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [hW.eventually_ge_atTop 0] with n hn
    exact mul_nonneg (by positivity) (crossoverDefectSetSum_nonneg _ (by positivity))
  · filter_upwards [hW.eventually_ge_atTop 0,hL,hX,hAX.eventually (Iio_mem_nhds zero_lt_one),hSqrt]
      with n hWn hLn hXn hAXn hSn
    have hx : 0≤x n := by unfold x; positivity
    have hLX : (L n:ℝ)*x n≤A*(W n*Real.exp (-(c/2)*W n)) :=
      (mul_le_mul hLn hXn hx (by positivity)).trans_eq (mul_assoc _ _ _)
    have hb := crossoverDefectSetSum_le_of_small (L n) hx (hLX.trans hAXn.le)
    calc
      _ ≤ (W n)^p*Real.exp (B*Real.sqrt (W n))*(2*((L n:ℝ)*x n)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hb.trans_eq (mul_assoc _ _ _)
      _ ≤ (W n)^p*Real.exp (c/4*W n)*(2*(A*(W n*Real.exp (-(c/2)*W n)))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hSn) (by positivity))
          (mul_le_mul_of_nonneg_left hLX (by norm_num)) (by positivity) (by positivity)
      _ = _ := by
        rw [pow_succ,show -(c/4)*W n=(c/4*W n)+(-(c/2)*W n) by ring,Real.exp_add]
        ring

end NHBandPoisson
