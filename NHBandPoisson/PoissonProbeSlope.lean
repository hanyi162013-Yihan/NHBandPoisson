module

public import NHBandPoisson.PoissonProbeLogMean
public import NHBandPoisson.PoissonProbeSupremum

/-! The normalized quotient derivative is represented by a measurable rational
function everywhere. On the pole-free disk it agrees with the derivative. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix Classical

namespace NHBandPoisson

variable {W n : ℕ}

def poissonProbeSlope (i : Site W n) (X : BandMatrix W n) (b : OpenRowColumns i → ℂ)
    (u : ℂ) : ℂ :=
  let Y := X.updateRow i (poissonProbeRow i b)
  (X.charpoly.derivative.eval u * Y.charpoly.eval u -
    X.charpoly.eval u * Y.charpoly.derivative.eval u) / Y.charpoly.eval u ^ 2 / (W : ℂ)

theorem measurable_poissonProbeSlope (i : Site W n) :
    Measurable fun p : (BandMatrix W n × (OpenRowColumns i → ℂ)) × ℂ ↦
      poissonProbeSlope i p.1.1 p.1.2 p.2 := by
  have hx : Continuous fun p : (BandMatrix W n × (OpenRowColumns i → ℂ)) × ℂ ↦
      (p.1.1,p.2) := by fun_prop
  have hy : Continuous fun p : (BandMatrix W n × (OpenRowColumns i → ℂ)) × ℂ ↦
      (p.1.1.updateRow i (poissonProbeRow i p.1.2),p.2) :=
    (Continuous.matrix_updateRow i (by fun_prop)
      ((continuous_poissonProbeRow i).comp (by fun_prop))).prodMk continuous_snd
  have hx' := continuous_eval_charpoly_joint.comp hx
  have hy' := continuous_eval_charpoly_joint.comp hy
  have dx := continuous_eval_charpoly_derivative_joint.comp hx
  have dy := continuous_eval_charpoly_derivative_joint.comp hy
  exact (((dx.mul hy').sub (hx'.mul dy)).measurable.div (hy'.pow 2).measurable).div_const _

theorem poissonProbeSlope_eq (i : Site W n) (X : BandMatrix W n) (b : OpenRowColumns i → ℂ)
    {u : ℂ} (h : (X.updateRow i (poissonProbeRow i b)).charpoly.eval u ≠ 0) :
    poissonProbeSlope i X b u = deriv (poissonRowRatio X i (poissonProbeRow i b)) u / (W : ℂ) :=
  congrArg (fun w : ℂ ↦ w / (W : ℂ))
    ((X.charpoly.hasDerivAt u).div
      ((X.updateRow i (poissonProbeRow i b)).charpoly.hasDerivAt u) h).deriv.symm

theorem analyticOnNhd_poissonProbeSlope (hW : 0 < W)
    (i : Site W n) (X : BandMatrix W n) (b : OpenRowColumns i → ℂ)
    {S : Set ℂ} (h : ∀ z ∈ S, (X.updateRow i (poissonProbeRow i b)).charpoly.eval z ≠ 0) :
    AnalyticOnNhd ℂ (poissonProbeSlope i X b) S := by
  intro z hz
  let Y := X.updateRow i (poissonProbeRow i b)
  have ha (P : Polynomial ℂ) : AnalyticAt ℂ (fun x : ℂ ↦ P.eval x) z := AnalyticOnNhd.eval_polynomial P z (mem_univ _)
  exact ((((ha X.charpoly.derivative).mul (ha Y.charpoly)).sub
    ((ha X.charpoly).mul (ha Y.charpoly.derivative))).div
      ((ha Y.charpoly).pow 2) (pow_ne_zero 2 (h z hz))).div analyticAt_const
        (Nat.cast_ne_zero.mpr hW.ne')

set_option maxHeartbeats 600000 in
theorem poissonProbeSupEvent_disk_le (hW : 0 < W) (i : Site W n)
    {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (q : ℂ × BandMatrix W n)
    {b : OpenRowColumns i → ℂ} (hb : b ∈ poissonProbeSupEvent i ρ A q) :
    ENNReal.ofReal ((3 * Real.pi * ρ ^ 2 / 8) * Real.log A) ≤
      ∫⁻ u in ball q.1 (2 * ρ), ENNReal.ofReal (poissonProbeLog (poissonProbeSlope i q.2 b u)) := by
  obtain ⟨hp,u,hu,ha⟩ := hb
  have hs : closedBall u ρ ⊆ ball q.1 (2 * ρ) := by
    intro w hw
    rw [mem_ball] at hu ⊢
    rw [mem_closedBall] at hw
    linarith [dist_triangle w u q.1]
  have hu' := hs (mem_closedBall_self hρ.le)
  have hlog : Real.log A ≤ poissonProbeLog (poissonProbeSlope i q.2 b u) := by
    apply Real.log_le_log hA
    apply le_max_of_le_right
    rw [poissonProbeSlope_eq i _ _ (hp u hu'),norm_div,Complex.norm_natCast]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < W)).mpr ha.le
  have hm : Measurable (poissonProbeSlope i q.2 b) :=
    (measurable_poissonProbeSlope i).comp ((measurable_const (a := (q.2,b))).prodMk measurable_id)
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlog (by positivity))).trans
    ((ofReal_poissonProbeLog_mul_le_lintegral_ball hm hρ
      ((analyticOnNhd_poissonProbeSlope hW i q.2 b hp).mono hs)).trans
      (lintegral_mono_set (ball_subset_closedBall.trans hs)))

end NHBandPoisson

