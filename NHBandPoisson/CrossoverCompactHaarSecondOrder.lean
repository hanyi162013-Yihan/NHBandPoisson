module

public import NHBandPoisson.GinibreExponentialHaarDensity
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The logarithm of the compact Haar density has an even second-order
expansion, with a remainder uniformly small relative to the squared log. -/

@[expose] public noncomputable section

open MeasureTheory Filter Matrix Set
open scoped Topology Interval BigOperators

namespace NHBandPoisson

theorem exists_abs_secondOrder_sub_le_of_fderiv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E→ℝ} (hf : ContDiffAt ℝ 2 f 0) (hD₀ : fderiv ℝ f 0=0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0,∀ x : E,‖x‖<δ →
      |f x-f 0-(1/2:ℝ)*iteratedFDeriv ℝ 2 f 0 (fun _ ↦ x)|≤ε*‖x‖^2 := by
  let D := iteratedFDeriv ℝ 2 f
  have hD : ContinuousAt D (0:E) := hf.continuousAt_iteratedFDeriv (k:=2) (by norm_num)
  have hSmall : ∀ᶠ x : E in 𝓝 0,‖D x-D 0‖<ε := by
    have hAt : ContinuousAt (fun x ↦ ‖D x-D 0‖) 0 := (hD.sub continuousAt_const).norm
    have hAt' : Tendsto (fun x : E ↦ ‖D x-D 0‖) (𝓝 0) (𝓝 (0:ℝ)) := by
      simpa only [ContinuousAt,sub_self,norm_zero] using hAt
    exact hAt'.eventually (Iio_mem_nhds hε)
  obtain ⟨δ,hδ,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hSmall.and (hf.eventually (by norm_num)))
  refine ⟨δ,hδ,?_⟩
  intro x hx
  let v : Fin 2→E := fun _ ↦ x
  have hT (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : s • x∈Metric.ball (0:E) δ := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans_lt hx
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n:=1) (f:=f) (x:=(0:E)) (y:=x)
    (fun t ht ↦ by rw [zero_add]; exact (hBall _ (hT t ht)).2.of_le (by norm_num))
  have hFx : f x=f 0+∫ t in (0:ℝ)..1,(1-t)*D (t • x) v := by
    simpa [D,v,Finset.sum_range_succ,iteratedFDeriv_zero_apply,iteratedFDeriv_one_apply,hD₀,
      smul_eq_mul] using hTaylor
  have hContD : ContinuousOn (fun t : ℝ ↦ D (t • x)) (Icc (0:ℝ) 1) := by
    intro t ht
    have hAt : ContinuousAt D (t • x) :=
      (hBall _ (hT t ht)).2.continuousAt_iteratedFDeriv (k:=2) (by norm_num)
    have hS : Continuous (fun s : ℝ ↦ s • x) := continuous_id.smul continuous_const
    exact (hAt.comp (f:=fun s : ℝ ↦ s • x) hS.continuousAt).continuousWithinAt
  have hCont : ContinuousOn (fun t : ℝ ↦ D (t • x) v) (Icc (0:ℝ) 1) :=
    (continuous_eval_const v).comp_continuousOn hContD
  have hAffine : Continuous (fun t : ℝ ↦ 1-t) := continuous_const.sub continuous_id
  have hI : IntervalIntegrable (fun t : ℝ ↦ (1-t)*D (t • x) v) volume 0 1 :=
    ((hAffine.continuousOn.mul hCont).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hJ : IntervalIntegrable (fun t : ℝ ↦ (1-t)*D 0 v) volume 0 1 :=
    (hAffine.mul continuous_const).intervalIntegrable _ _
  have hBase : (∫ t in (0:ℝ)..1,(1-t)*D 0 v)=(1/2:ℝ)*D 0 v := by
    have hAffineInt : (∫ t in (0:ℝ)..1,(1-t))=1/2 := by
      change (∫ t in (0:ℝ)..1,(fun _ : ℝ ↦ (1:ℝ)) t-id t)=_
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const]
      change (1-0:ℝ) • (1:ℝ)-(∫ t in (0:ℝ)..1,t)=_
      rw [integral_id]
      norm_num
    rw [intervalIntegral.integral_mul_const,hAffineInt]
  have hErr : f x-f 0-(1/2:ℝ)*D 0 v = ∫ t in (0:ℝ)..1,(1-t)*(D (t • x)-D 0) v := by
    rw [hFx,add_sub_cancel_left,← hBase,← intervalIntegral.integral_sub hI hJ]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [_root_.sub_apply,mul_sub]
  change |f x-f 0-(1/2:ℝ)*D 0 v|≤_
  rw [hErr,← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (C:=ε*‖x‖^2)
    (f:=fun t ↦ (1-t)*(D (t • x)-D 0) v) ?_
  · simpa only [sub_zero,abs_one,mul_one] using h
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [ht.1])).trans ?_
  have hOp := (D (t • x)-D 0).le_opNorm v
  have hProd : (∏ i,‖v i‖)=‖x‖^2 := by
    simp only [v,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [hProd] at hOp
  exact hOp.trans (mul_le_mul_of_nonneg_right (hBall _ (hT t ⟨ht.1.le,ht.2⟩)).1.le (sq_nonneg _))

variable {k : ℕ}
local notation "V" => (Fin k×Fin k→ℝ)

def crossoverCompactHaarLogQuadratic (x : V) : ℝ :=
  (1/2:ℝ)*iteratedFDeriv ℝ 2 (Real.log ∘ ginibreExponentialChartDensity) 0 (fun _ ↦ x)

theorem exists_abs_ginibreExponentialChartLog_sub_quadratic_le (k₀ : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0,∀ x : Fin k₀×Fin k₀→ℝ,‖x‖<δ →
      |Real.log (ginibreExponentialChartDensity x)-Real.log (ginibreExponentialChartDensity (0:Fin k₀×Fin k₀→ℝ))-
        crossoverCompactHaarLogQuadratic x|≤ε*‖x‖^2 := by
  let V₀ := Fin k₀×Fin k₀→ℝ
  let D := @ginibreExponentialChartDensity k₀
  have h0 : 0<D 0 := by rw [show D 0=_ from ginibreExponentialChartDensity_zero]; positivity
  have hf : ContDiffAt ℝ 2 (Real.log ∘ D) 0 :=
    (Real.contDiffAt_log.mpr h0.ne').comp 0 contDiffAt_ginibreExponentialChartDensity
  obtain ⟨C,r,hC,hr,hBound⟩ := exists_abs_log_ginibreExponentialChartDensity_sub_le_sq k₀
  have hDeriv : HasFDerivAt (Real.log ∘ D) (0:V₀→L[ℝ]ℝ) 0 := by
    apply hasFDerivAt_iff_isLittleO.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro c hc
    have hR : 0<min r (c/C) := lt_min hr (div_pos hc hC)
    filter_upwards [Metric.ball_mem_nhds (0:V₀) hR] with x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    have hSmall : C*‖x‖≤c := by
      simpa only [mul_comm] using (le_div_iff₀ hC).mp (hx.le.trans (min_le_right _ _))
    simp only [_root_.zero_apply,sub_zero,Function.comp_apply,Real.norm_eq_abs]
    calc
      _ ≤ C*‖x‖^2 := (hBound x (hx.trans_le (min_le_left _ _))).2
      _ = (C*‖x‖)*‖x‖ := by ring
      _ ≤ c*‖x‖ := mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
  exact exists_abs_secondOrder_sub_le_of_fderiv_zero hf hDeriv.fderiv hε

end NHBandPoisson
