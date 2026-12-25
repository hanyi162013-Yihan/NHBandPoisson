module

public import NHBandPoisson.ComplexDiskDerivativeBound
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Local harmonic control of the logarithmic derivative of a
holomorphic function without zeros. -/

@[expose] public section

open Complex MeasureTheory Filter Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem hasDerivAt_eq_of_eventuallyEq_realPart {f g : ℂ → ℂ} {w a b : ℂ}
    (hf : HasDerivAt f a w) (hg : HasDerivAt g b w)
    (he : (fun z ↦ (f z).re) =ᶠ[𝓝 w] fun z ↦ (g z).re) : a=b := by
  let A := reCLM.comp (a • (1:ℂ →L[ℝ] ℂ))
  let B := reCLM.comp (b • (1:ℂ →L[ℝ] ℂ))
  have hA : HasFDerivAt (fun z ↦ (f z).re) A w := reCLM.hasFDerivAt.comp w hf.complexToReal_fderiv
  have hB : HasFDerivAt (fun z ↦ (f z).re) B w :=
    (reCLM.hasFDerivAt.comp w hg.complexToReal_fderiv).congr_of_eventuallyEq he
  have h := hA.unique hB
  have hRe : a.re=b.re := by
    have hh := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) h
    simpa [A,B,smul_eq_mul] using hh
  have hIm : a.im=b.im := by
    have hh := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L I) h
    simpa [A,B,smul_eq_mul,mul_I_re] using hh
  exact Complex.ext hRe hIm

private theorem deriv_eq_logDeriv_of_realPart_log {g f : ℂ → ℂ} {w : ℂ}
    (hg : AnalyticAt ℂ g w) (h₀ : g w≠0) (hf : AnalyticAt ℂ f w)
    (hRe : (fun z ↦ (f z).re) =ᶠ[𝓝 w] fun z ↦ Real.log ‖g z‖) :
    deriv f w=deriv g w/g w := by
  let K (z : ℂ) := Complex.log (g z/g w)+(Real.log ‖g w‖:ℂ)
  have hγ : HasDerivAt (fun z ↦ g z/g w) (deriv g w/g w) w :=
    hg.differentiableAt.hasDerivAt.div_const _
  have hgw : g w/g w∈slitPlane := by rw [div_self h₀]; exact one_mem_slitPlane
  have hK : HasDerivAt K (deriv g w/g w) w := by
    have h := ((Complex.hasDerivAt_log hgw).comp w hγ).add_const ((Real.log ‖g w‖:ℝ):ℂ)
    unfold K
    simpa only [Function.comp_apply,div_self h₀,inv_one,one_mul] using h
  have hEq : (fun z ↦ (K z).re) =ᶠ[𝓝 w] fun z ↦ Real.log ‖g z‖ := by
    filter_upwards [hg.continuousAt.eventually_ne h₀] with z hz
    simp only [K,Complex.add_re,Complex.log_re,Complex.ofReal_re,norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr h₀),sub_add_cancel]
  exact hasDerivAt_eq_of_eventuallyEq_realPart hf.differentiableAt.hasDerivAt hK (hRe.trans hEq.symm)

set_option maxHeartbeats 1500000 in
theorem lintegral_logDeriv_le_of_zeroFree_ball {g : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hr : 0<r) (hR : r<R)
    (hg : AnalyticOnNhd ℂ g (ball c R)) (h₀ : ∀ w∈ball c R, g w≠0) :
    let a := (R-r)/2
    (∫⁻ w in ball c r, ENNReal.ofReal (‖deriv g w‖/‖g w‖))≤
      ENNReal.ofReal ((Real.pi*r^2)/(9*Real.pi*a^3/64))*
        ∫⁻ u in ball c R, ENNReal.ofReal |Real.log ‖g u‖| := by
  classical
  intro a
  let A := 9*Real.pi*a^3/64
  let U := ball c R
  have ha : 0<a := by dsimp [a]; linarith
  have hA : 0<A := by unfold A; positivity
  have hH : InnerProductSpace.HarmonicOnNhd (fun w ↦ Real.log ‖g w‖) U :=
    fun w hw ↦ (hg w hw).harmonicAt_log_norm (h₀ w hw)
  obtain ⟨v,hv,hvRe⟩ := hH.exists_analyticOnNhd_ball_re_eq
  let f := U.indicator v
  have hMeas : Measurable f := by
    change Measurable (U.piecewise v (fun _ ↦ 0))
    exact hv.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have hEq (w : ℂ) (hw : w∈U) : f =ᶠ[𝓝 w] v := by
    filter_upwards [(isOpen_ball.mem_nhds hw : U∈𝓝 w)] with z hz
    exact indicator_of_mem hz _
  have hFa : AnalyticOnNhd ℂ f U := fun w hw ↦ (hv w hw).congr (hEq w hw).symm
  have hReEq : EqOn (fun w ↦ (f w).re) (fun w ↦ Real.log ‖g w‖) U := by
    intro w hw
    change (f w).re=Real.log ‖g w‖
    rw [show f w=v w from indicator_of_mem hw _]
    exact hvRe hw
  let M := ∫⁻ u in U, ENNReal.ofReal |Real.log ‖g u‖|
  have hPoint (w : ℂ) (hw : w∈ball c r) :
      ENNReal.ofReal (‖deriv g w‖/‖g w‖)≤ENNReal.ofReal A⁻¹*M := by
    have hwU : w∈U := ball_subset_ball hR.le hw
    have hBall : closedBall w a⊆U := by
      intro u hu
      have hDist : dist u c ≤ dist u w+dist w c := dist_triangle _ _ _
      have hu' := mem_closedBall.mp hu
      have hw' := mem_ball.mp hw
      apply mem_ball.mpr
      dsimp [a] at hu'
      linarith
    have hLocal : (fun u ↦ (f u).re) =ᶠ[𝓝 w] fun u ↦ Real.log ‖g u‖ := by
      filter_upwards [(isOpen_ball.mem_nhds hwU : U∈𝓝 w)] with u hu
      exact hReEq hu
    have hDer := deriv_eq_logDeriv_of_realPart_log (hg w hwU) (h₀ w hwU) (hFa w hwU) hLocal
    have hB := ofReal_norm_deriv_mul_le_lintegral_abs_re hMeas ha ((hFa.mono hBall).differentiableOn)
    rw [hDer,norm_div] at hB
    have hInt : (∫⁻ z in ball w a, ENNReal.ofReal |(f z).re|)≤M := by
      calc
        _ = ∫⁻ z in ball w a, ENNReal.ofReal |Real.log ‖g z‖| :=
          setLIntegral_congr_fun measurableSet_ball (fun z hz ↦ by
            have he : (f z).re=Real.log ‖g z‖ := hReEq (hBall (ball_subset_closedBall hz))
            rw [he])
        _ ≤ _ := lintegral_mono' (Measure.restrict_mono (ball_subset_closedBall.trans hBall) le_rfl) le_rfl
    have hM := mul_le_mul_of_nonneg_left (hB.trans hInt) (a := ENNReal.ofReal A⁻¹) zero_le
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),inv_mul_cancel_left₀ hA.ne'] at hM
    exact hM
  calc
    _ ≤ ∫⁻ _w in ball c r, ENNReal.ofReal A⁻¹*M := setLIntegral_mono measurable_const hPoint
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Complex.volume_ball]
      have hVol : (NNReal.pi:ℝ≥0∞)*ENNReal.ofReal r^2 = ENNReal.ofReal (Real.pi*r^2) := by
        rw [ENNReal.ofReal_mul Real.pi_pos.le,ENNReal.ofReal_pow hr.le,← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
      rw [mul_comm (ENNReal.ofReal r^2),hVol]
      rw [mul_right_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),mul_comm A⁻¹,← div_eq_mul_inv]

end NHBandPoisson
