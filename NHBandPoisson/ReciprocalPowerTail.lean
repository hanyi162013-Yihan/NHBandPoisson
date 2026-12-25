module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The integral test gives exact leading asymptotics for shifted
tails of reciprocal integer powers. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem summable_reciprocal_power_succ_tail {p : ℕ} (hp : 0 < p) (N : ℕ) :
    Summable (fun k : ℕ ↦ 1/(((N+k:ℕ):ℝ)+1)^(p+1)) := by
  have h := (summable_nat_add_iff (N+1)).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < p+1 by omega))
  exact h.congr fun k ↦ by congr 2; push_cast; ring

theorem reciprocal_power_succ_tail_bounds {p N : ℕ} (hp : 0 < p) (hN : 0 < N) :
    1/((p:ℝ)*((N:ℝ)+1)^p) ≤ (∑' k : ℕ, 1/(((N+k:ℕ):ℝ)+1)^(p+1)) ∧
      (∑' k : ℕ, 1/(((N+k:ℕ):ℝ)+1)^(p+1)) ≤ 1/((p:ℝ)*(N:ℝ)^p) := by
  let F (x : ℝ) := 1/x^(p+1)
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  have hPos (s : ℕ) (hs : 0 < s) : 0 < (s:ℝ) := by exact_mod_cast hs
  have hAnti (s : ℕ) (hs : 0 < s) : AntitoneOn F (Ici (s:ℝ)) := by
    intro x hx y _ hxy
    have hx₀ : 0 < x := (hPos s hs).trans_le hx
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hx₀ _) (pow_le_pow_left₀ hx₀.le hxy _)
  have hNonneg (s : ℕ) (hs : 0 < s) (x : ℝ) (hx : x ∈ Ioi (s:ℝ)) : 0 ≤ F x :=
    div_nonneg zero_le_one (pow_pos ((hPos s hs).trans hx) _).le
  have hSummable : Summable (fun k : ℕ ↦ F k) :=
    Real.summable_one_div_nat_pow.mpr (show 1 < p+1 by omega)
  have hInt (s : ℕ) (hs : 0 < s) :
      IntegrableOn F (Ioi (s:ℝ)) ∧ (∫ t in Ioi (s:ℝ), F t) = 1/((p:ℝ)*(s:ℝ)^p) := by
    have he (t : ℝ) (ht : t ∈ Ioi (s:ℝ)) : t ^ (-(p:ℝ)-1) = F t := by
      rw [show -(p:ℝ)-1 = -((p+1:ℕ):ℝ) by push_cast; ring,
        Real.rpow_neg ((hPos s hs).trans ht).le, Real.rpow_natCast]
      exact (one_div _).symm
    have hr : -(p:ℝ)-1 < -1 := by linarith
    refine ⟨(integrableOn_Ioi_rpow_of_lt hr (hPos s hs)).congr_fun he measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt hr (hPos s hs),
      show -(p:ℝ)-1+1 = -(p:ℝ) by ring, Real.rpow_neg (hPos s hs).le, Real.rpow_natCast,
      neg_div_neg_eq, ← one_div, div_div, mul_comm _ (p:ℝ)]
  have hTerms (k : ℕ) : F ((k+N+1:ℕ):ℝ) = 1/(((N+k:ℕ):ℝ)+1)^(p+1) := by
    unfold F
    congr 2
    push_cast
    ring
  have hU := (hAnti N hN).tsum_comp_add_le_integral N (hInt N hN).1 (hNonneg N hN)
  have hN₁ : 0 < N+1 := by omega
  have hL := (hAnti (N+1) hN₁).integral_le_tsum_comp_add (N+1) hSummable (hNonneg (N+1) hN₁)
  rw [(hInt (N+1) hN₁).2] at hL
  rw [(hInt N hN).2] at hU
  simp_rw [← Nat.add_assoc, hTerms] at hL
  simp_rw [hTerms] at hU
  exact ⟨by simpa only [Nat.cast_add, Nat.cast_one] using hL,hU⟩

theorem tendsto_pow_mul_reciprocal_power_succ_tail {p : ℕ} (hp : 0 < p) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^p * (∑' k : ℕ, 1/(((N+k:ℕ):ℝ)+1)^(p+1))) atTop
      (𝓝 (1/(p:ℝ))) := by
  have hRatio : Tendsto (fun N : ℕ ↦ (N:ℝ)/((N:ℝ)+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun N : ℕ ↦ (1:ℝ)/((N:ℝ)+1)) atTop (𝓝 0))
    refine (show Tendsto (fun N : ℕ ↦ 1-(1:ℝ)/((N:ℝ)+1)) atTop (𝓝 1) by simpa using h).congr fun N ↦ ?_
    have hN : 0 < (N:ℝ)+1 := by positivity
    field_simp [hN.ne'] <;> ring
  have hLow : Tendsto (fun N : ℕ ↦ (1/(p:ℝ))*((N:ℝ)/((N:ℝ)+1))^p)
      atTop (𝓝 (1/(p:ℝ))) := by simpa using (hRatio.pow p).const_mul (1/(p:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have h := mul_le_mul_of_nonneg_left (reciprocal_power_succ_tail_bounds hp hN).1
      (show 0 ≤ (N:ℝ)^p by positivity)
    have hn : 0 < (N:ℝ)+1 := by positivity
    exact (show (1/(p:ℝ))*((N:ℝ)/((N:ℝ)+1))^p =
      (N:ℝ)^p*(1/((p:ℝ)*((N:ℝ)+1)^p)) by
        rw [div_pow]
        have hp₀ : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
        field_simp [hn.ne',hp₀] <;> ring).le.trans h
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    calc
      _ ≤ (N:ℝ)^p*(1/((p:ℝ)*(N:ℝ)^p)) :=
        mul_le_mul_of_nonneg_left (reciprocal_power_succ_tail_bounds hp hN).2 (by positivity)
      _ = _ := by field_simp [hn.ne']

end NHBandPoisson
