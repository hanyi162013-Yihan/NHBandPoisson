module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Tactic

/-! The log-factorial estimate uniform in the number of sites. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def ginibreStirlingLogError (n : ℕ) : ℝ :=
  Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi)

theorem ginibreStirlingLogError_bounds {n : ℕ} (hn : 0<n) :
    0≤ginibreStirlingLogError n ∧ ginibreStirlingLogError n≤(12*(n:ℝ))⁻¹ := by
  let f (m : ℕ) := Real.log (Stirling.stirlingSeq m)
  let b (m : ℕ) := (12*(m:ℝ))⁻¹
  have hstep (m : ℕ) (hm : 0<m) : f m-f (m+1)≤b m-b (m+1) := by
    have h := Stirling.log_stirlingSeq_sdiff_le m
    refine h.trans_eq ?_
    dsimp [b]
    push_cast
    have hm' : (0:ℝ)<m := by exact_mod_cast hm
    field_simp
    ring
  have hlong (m : ℕ) : f n-f (n+m)≤b n-b (n+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hstep (n+m) (by omega)
      rw [Nat.add_succ]
      linarith
  have hlim : Tendsto (fun m : ℕ ↦ f (n+m)) atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have h := (Real.continuousAt_log (x:=Real.sqrt Real.pi) (by positivity)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n))
    simpa only [Function.comp_def,Nat.add_comm,f] using h
  have hupper : f n≤Real.log (Real.sqrt Real.pi)+b n := by
    apply ge_of_tendsto (hlim.add_const (b n))
    filter_upwards with m
    have hb : 0≤b (n+m) := by unfold b; positivity
    linarith [hlong m]
  exact ⟨sub_nonneg.mpr (Real.log_le_log (by positivity) (Stirling.sqrt_pi_le_stirlingSeq hn.ne')),
    sub_le_iff_le_add.mpr (by simpa only [add_comm] using hupper)⟩

theorem ginibreLogFactorial_eq_stirling {n : ℕ} (hn : 0<n) :
    Real.log (n.factorial:ℝ) =
      ((n:ℝ)+1/2)*Real.log n-(n:ℝ)+Real.log (2*Real.pi)/2+ginibreStirlingLogError n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  unfold ginibreStirlingLogError
  rw [Stirling.log_stirlingSeq_formula,Real.log_div hn'.ne' (Real.exp_ne_zero _),
    Real.log_exp,Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num : (2:ℝ)≠0) hn'.ne',
    Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_pos.ne']
  ring

def ginibreShiftedFactorialLogError (n j : ℕ) : ℝ :=
  Real.log ((n+j).factorial:ℝ)-Real.log (n.factorial:ℝ)-(j:ℝ)*Real.log n

theorem ginibreShiftedFactorialLogError_bounds {n : ℕ} (hn : 0<n) (j : ℕ) :
    0≤ginibreShiftedFactorialLogError n j ∧ ginibreShiftedFactorialLogError n j≤(j:ℝ)^2/n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  induction j with
  | zero => simp [ginibreShiftedFactorialLogError]
  | succ j ih =>
    have h : ginibreShiftedFactorialLogError n (j+1)=ginibreShiftedFactorialLogError n j+
        Real.log (1+((j:ℝ)+1)/n) := by
      have hv : (((n+j+1:ℕ):ℝ))/(n:ℝ)=1+((j:ℝ)+1)/n := by
        push_cast
        field_simp
        ring
      have hlog : Real.log ((n+j+1:ℕ):ℝ)=Real.log n+Real.log (1+((j:ℝ)+1)/n) := by
        rw [← hv,Real.log_div (by positivity) hn'.ne']
        ring
      unfold ginibreShiftedFactorialLogError
      rw [Nat.add_succ,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),hlog]
      push_cast
      ring
    rw [h]
    have hnon : 0≤((j:ℝ)+1)/n := by positivity
    have hp : 0≤Real.log (1+((j:ℝ)+1)/n) := Real.log_nonneg (by linarith)
    have hq : Real.log (1+((j:ℝ)+1)/n)≤((j:ℝ)+1)/n := by
      have h := Real.log_le_sub_one_of_pos (show 0<1+((j:ℝ)+1)/n by positivity)
      linarith
    refine ⟨add_nonneg ih.1 hp,(add_le_add ih.2 hq).trans ?_⟩
    rw [← add_div,Nat.cast_succ]
    apply div_le_div_of_nonneg_right _ hn'.le
    nlinarith [show (0:ℝ)≤j by positivity]

end NHBandPoisson
