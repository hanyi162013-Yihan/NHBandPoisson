module

public import NHBandPoisson.GrowingDensityBetaMomentAsymptotics
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of the exact tilted Beta response moments. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval Topology

namespace NHBandPoisson

theorem hasDerivAt_growingDensityPinBetaMoment (n a : ℕ) (t : ℝ) :
    HasDerivAt (growingDensityPinBetaMoment n a)
      (((n:ℝ)+2)*growingDensityPinBetaMoment n (a+1) t) t := by
  let w : ℝ := (n:ℝ)+2
  let E := Ioc (0:ℝ) 1
  let μ : Measure ℝ := volume.restrict E
  let F (v u : ℝ) := growingDensityPinBeta n u*u^a*Real.exp (w*v*u)
  let D (v u : ℝ) := w*F v u*u
  have hw : 0 < w := by dsimp [w]; positivity
  have hF (v : ℝ) : Continuous (F v) := by unfold F growingDensityPinBeta; fun_prop
  have hD (v : ℝ) : Continuous (D v) := ((hF v).const_mul w).mul continuous_id
  have hDiff (v u : ℝ) : HasDerivAt (fun k ↦ F k u) (D v u) v := by
    have h := (((hasDerivAt_id v).const_mul w).mul_const u).exp.const_mul
      (growingDensityPinBeta n u*u^a)
    convert h using 1
    all_goals simp only [D, F, id_eq, mul_one]
    all_goals ring
  have hDom : ∀ᵐ u ∂μ, ∀ v ∈ Metric.ball t 1,
      ‖D v u‖ ≤ w*((n:ℝ)+1)*Real.exp (w*(|t|+1)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    apply ae_of_all
    intro u hu v hv
    have hu₀ : 0 ≤ u := hu.1.le
    have hu₁ : u ≤ 1 := hu.2
    have hV : v ≤ |t|+1 := by
      have hdist : |v-t| < 1 := by simpa [Real.dist_eq] using hv
      linarith only [(abs_lt.mp hdist).2, le_abs_self t]
    have hArg : w*v*u ≤ w*(|t|+1) := by
      calc
        _ ≤ (w*(|t|+1))*u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hw.le) hu₀
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hu₁
    have hB₀ : 0 ≤ growingDensityPinBeta n u := by
      unfold growingDensityPinBeta
      positivity [sub_nonneg.mpr hu₁]
    have hB₁ : growingDensityPinBeta n u ≤ (n:ℝ)+1 := by
      unfold growingDensityPinBeta
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))
    unfold D F
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (w*(growingDensityPinBeta n u*u^a*Real.exp (w*v*u))) :=
        mul_le_of_le_one_right (by positivity) hu₁
      _ = (w*(growingDensityPinBeta n u*u^a))*Real.exp (w*v*u) := by ring
      _ ≤ _ := by
        have hPow : u^a ≤ 1 := pow_le_one₀ hu₀ hu₁
        have hE := Real.exp_le_exp.mpr hArg
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right hB₀ hPow).trans hB₁) hw.le) hE (Real.exp_nonneg _) (by positivity)
  have hI : Integrable (F t) μ := ((hF t).intervalIntegrable 0 1).1
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := D)
    (Metric.ball_mem_nhds t zero_lt_one) (.of_forall fun v ↦ (hF v).aestronglyMeasurable)
    hI (hD t).aestronglyMeasurable hDom (integrable_const _) (.of_forall fun u v _ ↦ hDiff v u)).2
  have hEq : growingDensityPinBetaMoment n a = (fun v ↦ ∫ u, F v u ∂μ) := by
    funext v
    unfold μ E growingDensityPinBetaMoment
    rw [intervalIntegral.integral_of_le zero_le_one]
  rw [hEq]
  convert h using 1
  unfold D growingDensityPinBetaMoment
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  congr 1
  funext u
  unfold F
  rw [pow_succ]
  ring

theorem hasDerivAt_growingDensityScaledBetaMoment (n a : ℕ) (t : ℝ) :
    HasDerivAt (growingDensityScaledBetaMoment n a) (growingDensityScaledBetaMoment n (a+1) t) t := by
  have h := (hasDerivAt_growingDensityPinBetaMoment n a t).const_mul (((n:ℝ)+2)^a)
  convert h using 1
  · rfl
  · unfold growingDensityScaledBetaMoment
    rw [pow_succ, mul_assoc]

theorem hasDerivAt_growingDensityBetaFirstCorrection {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt growingDensityBetaFirstCorrection (growingDensityBetaFirstCorrectionSlope t) t := by
  have h := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have hne : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have h2 := (hasDerivAt_const t (2:ℝ)).div (h.pow 2) (pow_ne_zero _ hne)
  have h3 := (hasDerivAt_const t (1:ℝ)).div (h.pow 3) (pow_ne_zero _ hne)
  have h1 := (hasDerivAt_const t (1:ℝ)).div h hne
  convert (h2.sub h3).sub h1 using 1
  · rfl
  · unfold growingDensityBetaFirstCorrectionSlope
    simp only [Pi.pow_apply, Pi.sub_apply, id_eq, zero_sub]
    field_simp [hne]
    ring

end NHBandPoisson
