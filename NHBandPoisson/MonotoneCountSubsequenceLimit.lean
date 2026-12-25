module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! A nondecreasing count has the same asymptotic rate along a
subsequence with successive index ratios tending to one. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace NHBandPoisson

private theorem exists_mono_nat_bracket {s : ℕ → ℕ} (hs : Monotone s)
    (hGrow : Tendsto s atTop atTop) {K n : ℕ} (hK : s K ≤ n) :
    ∃ k ≥ K, s k ≤ n ∧ n < s (k+1) := by
  have hP : ∃ m, n < s m := (hGrow.eventually (eventually_gt_atTop n)).exists
  have hm : K < Nat.find hP := by
    by_contra! h
    exact (Nat.find_spec hP).not_ge ((hs h).trans hK)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find hP ≠ 0)
  have hIn := Nat.find_spec hP
  rw [hk] at hIn
  refine ⟨k,by omega,le_of_not_gt ?_,hIn⟩
  exact Nat.find_min hP (by omega)

theorem tendsto_natCount_div_of_subsequence {A : ℕ → ℝ} (hMono : Monotone A) (hPos : ∀ n, 0 ≤ A n)
    {s : ℕ → ℕ} (hs : Monotone s) (hsPos : ∀ k, 0 < s k) (hsGrow : Tendsto s atTop atTop)
    {L : ℝ} (hA : Tendsto (fun k ↦ A (s k)/(s k:ℝ)) atTop (𝓝 L))
    (hRatio : Tendsto (fun k ↦ (s k:ℝ)/(s (k+1):ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ A n/(n:ℝ)) atTop (𝓝 L) := by
  have hS (k : ℕ) : 0 < (s k : ℝ) := by exact_mod_cast hsPos k
  have hLower : Tendsto (fun k ↦ A (s k)/(s (k+1):ℝ)) atTop (𝓝 L) := by
    have h := hA.mul hRatio
    rw [mul_one] at h
    refine h.congr fun k ↦ ?_
    field_simp [(hS k).ne',(hS (k+1)).ne']
  have hUpper : Tendsto (fun k ↦ A (s (k+1))/(s k:ℝ)) atTop (𝓝 L) := by
    have h := (hA.comp (tendsto_add_atTop_nat 1)).mul (hRatio.inv₀ one_ne_zero)
    rw [inv_one,mul_one] at h
    refine h.congr fun k ↦ ?_
    change (A (s (k+1))/(s (k+1):ℝ))*((s k:ℝ)/(s (k+1):ℝ))⁻¹ = _
    field_simp [(hS k).ne',(hS (k+1)).ne']
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hL := (tendsto_order.mp hLower).1 (L-ε) (by linarith)
  have hU := (tendsto_order.mp hUpper).2 (L+ε) (by linarith)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hL.and hU)
  filter_upwards [eventually_ge_atTop (s K)] with n hn
  obtain ⟨k,hk,hkn,hnk⟩ := exists_mono_nat_bracket hs hsGrow hn
  have hN : 0 < (n:ℝ) := (hS k).trans_le (by exact_mod_cast hkn)
  have lo : A (s k)/(s (k+1):ℝ) ≤ A n/(n:ℝ) :=
    (div_le_div_of_nonneg_right (hMono hkn) (hS (k+1)).le).trans
      (div_le_div_of_nonneg_left (hPos n) hN (by exact_mod_cast hnk.le))
  have hi : A n/(n:ℝ) ≤ A (s (k+1))/(s k:ℝ) :=
    (div_le_div_of_nonneg_right (hMono hnk.le) hN.le).trans
      (div_le_div_of_nonneg_left (hPos _) (hS k) (by exact_mod_cast hkn))
  rw [Real.dist_eq,abs_lt]
  have hl := (hK k hk).1.trans_le lo
  have hr := hi.trans_lt (hK k hk).2
  constructor <;> linarith

end NHBandPoisson
