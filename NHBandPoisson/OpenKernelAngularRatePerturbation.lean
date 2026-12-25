module

public import NHBandPoisson.OpenKernelHomogeneousDensity

/-! The terminal angular average admits a global rate comparison and a
width-independent log slope below the beta-tail exponent. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem abs_kernelTerminalAngularRate_radius_sub_le (q r u : ℝ) :
    |kernelTerminalAngularRate q u - kernelTerminalAngularRate r u| ≤ 3 * |q - r| := by
  have hD : 0 < 1 + Real.exp (-u) := by positivity
  unfold kernelTerminalAngularRate
  rw [← sub_div, ← mul_sub, abs_div, abs_of_pos hD, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  exact div_le_self (by positivity) (by linarith only [Real.exp_pos (-u)])

theorem abs_log_kernelReferenceAngularAverage_rate_sub_le {n k : ℕ} (hk : 100 ≤ k)
    (z : ℂ) (y : Fin n → ℝ) {u v : ℝ}
    (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v) (hu : u ≤ 24 / 25) (hv : v ≤ 24 / 25) :
    |Real.log (kernelReferenceAngularAverage k z y u) -
      Real.log (kernelReferenceAngularAverage k z y v)| ≤ 255000 * |u - v| := by
  let c : ℝ := 1 / 50
  have hGap : c * ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) - (24 / 25) * ((k + 2 : ℕ) : ℝ) := by
    have hk' : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold c
    push_cast
    linarith only [hk']
  have hP (i j : Fin (k + 2)) : 0 < kernelReferenceBranchPrefactor i j z y :=
    mul_pos (openPathPrefactorMass_pos _) (kernelReferenceBranchSum_pos (by omega) i j z y)
  have h := abs_log_kernelThetaAffineMoment_sub_le k (hP 0 0)
    (hP 0 (kernelReferenceTransverseIndex (k + 1) (Nat.zero_lt_succ k)))
    (by norm_num [c] : 0 < c) hu₀ hv₀ hu hv hGap
  simpa only [kernelReferenceAngularAverage, show 2 / c ^ 3 + 2 / c ^ 2 = (255000 : ℝ) by norm_num [c]] using h

theorem kernelReferenceAngularAverage_rate_le {n : ℕ} (k : ℕ) (z : ℂ)
    (y : Fin n → ℝ) (u v : ℝ) :
    kernelReferenceAngularAverage k z y u ≤
      Real.exp (((k + 2 : ℕ) : ℝ) * |u - v|) * kernelReferenceAngularAverage k z y v := by
  let W : ℝ := (k + 2 : ℕ)
  let P := kernelReferencePrefactor (k + 1) (Nat.zero_lt_succ k) z y
  let F (a θ : ℝ) := Real.exp (a * W * θ) * P θ
  let ν := kernelThetaLaw (k + 1)
  have hW : 0 < W := by unfold W; positivity
  have hI (a : ℝ) : Integrable (F a) ν := integrable_kernelTheta_boundedContinuous _
    ((show Continuous (fun θ : ℝ ↦ Real.exp (a * W * θ)) from by fun_prop).mul
      (continuous_kernelReferencePrefactor_angle (Nat.zero_lt_succ k) z y))
  have hPoint : ∀ᵐ θ ∂ν, F u θ ≤ Real.exp (W * |u - v|) * F v θ := by
    filter_upwards [ae_kernelThetaLaw_bounds (k + 1)] with θ hθ
    have hS := (mul_le_mul_of_nonneg_right (le_abs_self (u - v)) (mul_nonneg hW.le hθ.1)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ.2 hW.le) (abs_nonneg (u - v)))
    have hArg : u * W * θ ≤ W * |u - v| + v * W * θ := by linarith only [hS]
    unfold F
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hArg)
      (kernelReferencePrefactor_pos (Nat.zero_lt_succ k) z y θ hθ.1 hθ.2).le
  rw [kernelReferenceAngularAverage_eq_integral, kernelReferenceAngularAverage_eq_integral, ← integral_const_mul]
  exact integral_mono_ae (hI u) ((hI v).const_mul _) hPoint

theorem kernelTerminalAngularRate_le_clipping_of_near_twoFifths {q u : ℝ}
    (hq : q ≤ 21 / 50) (hu : |u| ≤ 1) : kernelTerminalAngularRate q u ≤ 24 / 25 := by
  have hExp : (1 / 3 : ℝ) ≤ Real.exp (-u) := by
    have h := Real.exp_le_exp.mpr ((le_abs_self u).trans hu)
    have h' : Real.exp u ≤ 3 := h.trans (by linarith only [Real.exp_one_lt_d9])
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    simpa only [one_div, inv_inv] using h'
  unfold kernelTerminalAngularRate
  apply (div_le_iff₀ (by positivity : 0 < 1 + Real.exp (-u))).mpr
  linarith only [hq, hExp]

end NHBandPoisson
