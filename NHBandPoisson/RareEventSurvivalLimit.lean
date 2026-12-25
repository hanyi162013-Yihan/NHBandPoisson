module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic

/-! The probability of avoiding independent rare events converges
to the exponential of the negative limiting expected count. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem abs_survival_pow_sub_le {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (n : ℕ) : |(1-p)^n-(1-q)^n| ≤ (n:ℝ)*|p-q| := by
  have hP : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  have hQ : 0 ≤ 1-q := sub_nonneg.mpr hq.2
  refine (abs_pow_sub_pow_le (1-p) (1-q) n).trans ?_
  rw [abs_of_nonneg hP,abs_of_nonneg hQ,show 1-p-(1-q) = -(p-q) by ring,abs_neg]
  have hBase : max (1-p) (1-q) ≤ 1 := max_le (sub_le_self _ hp.1) (sub_le_self _ hq.1)
  have hPow : (max (1-p) (1-q))^(n-1) ≤ 1 := pow_le_one₀ (hP.trans (le_max_left _ _)) hBase
  exact (mul_le_of_le_one_right (by positivity) hPow).trans_eq (mul_comm _ _)

theorem tendsto_survival_pow_of_tendsto_mul {p : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0:ℝ) 1)
    (h : Tendsto (fun n : ℕ ↦ (n:ℝ)*p n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (1-p n)^n) atTop (𝓝 (Real.exp (-a))) := by
  have hRef : Tendsto (fun n : ℕ ↦ (1-a/(n:ℝ))^n) atTop (𝓝 (Real.exp (-a))) := by
    simpa only [neg_div,sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-a)
  have hErr : Tendsto (fun n : ℕ ↦ |(n:ℝ)*p n-a|) atTop (𝓝 0) := by
    simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp h
  have hDelta : Tendsto (fun n : ℕ ↦ (1-p n)^n-(1-a/(n:ℝ))^n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hErr
    filter_upwards [hp,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop a,
      eventually_gt_atTop (0:ℕ)] with n hp hn hn₀
    have hN : 0 < (n:ℝ) := by exact_mod_cast hn₀
    have hQ : a/(n:ℝ) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg ha hN.le,(div_le_one hN).mpr hn⟩
    refine (abs_survival_pow_sub_le hp hQ n).trans_eq ?_
    calc
      _ = |(n:ℝ)*(p n-a/(n:ℝ))| := by rw [abs_mul,abs_of_nonneg hN.le]
      _ = _ := by rw [mul_sub,← mul_div_assoc,mul_div_cancel_left₀ _ hN.ne']
  have hSum := hDelta.add hRef
  rw [zero_add] at hSum
  exact hSum.congr fun _ ↦ sub_add_cancel _ _

end NHBandPoisson
