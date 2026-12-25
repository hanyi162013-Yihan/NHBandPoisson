module

public import NHBandPoisson.RareEventSurvivalLimit
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Below the sample-size scale, the first error term for independent
rare-event survival comes from the expected event count. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem abs_survival_pow_sub_exp_le {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |(1-p)^n-Real.exp (-((n:ℝ)*p))| ≤ (n:ℝ)*p^2 := by
  let q := 1-Real.exp (-p)
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.1)),
      sub_le_self _ (Real.exp_pos _).le⟩
  have hPow : (1-q)^n = Real.exp (-((n:ℝ)*p)) := by
    unfold q
    rw [sub_sub_cancel,← Real.exp_nat_mul,mul_neg]
  have hErr : |p-q| ≤ p^2 := by
    have hp' : |-p| ≤ 1 := by rw [abs_neg,abs_of_nonneg hp.1]; exact hp.2
    rw [show p-q = Real.exp (-p)-1-(-p) by unfold q; ring]
    simpa only [neg_sq] using Real.abs_exp_sub_one_sub_id_le hp'
  rw [← hPow]
  exact (abs_survival_pow_sub_le hp hq n).trans (mul_le_mul_of_nonneg_left hErr (Nat.cast_nonneg _))

theorem tendsto_scaled_survival_pow_sub_exp {s p : ℕ → ℝ} {a : ℝ}
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0:ℝ) 1) (hs₀ : ∀ᶠ n in atTop, 0 ≤ s n)
    (hs : Tendsto (fun n : ℕ ↦ s n/(n:ℝ)) atTop (𝓝 0))
    (h : Tendsto (fun n : ℕ ↦ (n:ℝ)*p n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ s n*((1-p n)^n-Real.exp (-((n:ℝ)*p n)))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have hLim := hs.mul (h.pow 2)
  rw [zero_mul] at hLim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hLim
  filter_upwards [hp,hs₀,eventually_gt_atTop (0:ℕ)] with n hp hs hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_mul,abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left (abs_survival_pow_sub_exp_le hp n) hs).trans_eq
    (by field_simp [hn₀.ne'])

theorem tendsto_scaled_survival_pow_sub_limit {s p : ℕ → ℝ} {a k : ℝ}
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0:ℝ) 1) (hs₀ : ∀ᶠ n in atTop, 0 ≤ s n)
    (hs : Tendsto (fun n : ℕ ↦ s n/(n:ℝ)) atTop (𝓝 0))
    (h : Tendsto (fun n : ℕ ↦ (n:ℝ)*p n) atTop (𝓝 a))
    (hFirst : Tendsto (fun n : ℕ ↦ s n*((n:ℝ)*p n-a)) atTop (𝓝 k)) :
    Tendsto (fun n : ℕ ↦ s n*((1-p n)^n-Real.exp (-a))) atTop
      (𝓝 (-k*Real.exp (-a))) := by
  let D := dslope Real.exp (-a)
  have hD : Tendsto D (𝓝 (-a)) (𝓝 (Real.exp (-a))) := by
    have hC : ContinuousAt D (-a) :=
      continuousAt_dslope_same.mpr (Real.hasDerivAt_exp (-a)).differentiableAt
    simpa only [D,dslope_same,(Real.hasDerivAt_exp (-a)).deriv] using hC.tendsto
  have hL := hFirst.neg.mul (hD.comp h.neg)
  have hExp : Tendsto (fun n : ℕ ↦ s n*(Real.exp (-((n:ℝ)*p n))-Real.exp (-a)))
      atTop (𝓝 (-k*Real.exp (-a))) := by
    refine hL.congr fun n ↦ ?_
    have he := sub_smul_dslope Real.exp (-a) (-((n:ℝ)*p n))
    change (-((n:ℝ)*p n)-(-a))*D (-((n:ℝ)*p n)) =
      Real.exp (-((n:ℝ)*p n))-Real.exp (-a) at he
    change -(s n*((n:ℝ)*p n-a))*D (-((n:ℝ)*p n)) = _
    rw [← he]
    ring
  have hSum := (tendsto_scaled_survival_pow_sub_exp hp hs₀ hs h).add hExp
  rw [zero_add] at hSum
  refine hSum.congr fun n ↦ ?_
  ring

end NHBandPoisson
