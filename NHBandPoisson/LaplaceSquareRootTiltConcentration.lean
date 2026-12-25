module

public import NHBandPoisson.NonnegativeLaplaceCutoffBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The weight exp(-s²x) concentrates on a shrinking interval when
the log transform divided by s tends to a negative constant. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_log_probabilityLaplace_sq_rescaled_div_atTop {P : ProbabilityMeasure ℝ}
    {c : ℝ} (h : Tendsto (fun s : ℝ ↦ Real.log (realProbabilityLaplace P (s^2))/s) atTop (𝓝 (-c)))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s : ℝ ↦ Real.log (realProbabilityLaplace P ((r*s)^2))/s) atTop (𝓝 (-c*r)) := by
  have h' := (h.comp (tendsto_id.const_mul_atTop hr)).mul_const r
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  change Real.log (realProbabilityLaplace P ((r*s)^2))/(r*s)*r = _
  field_simp [hr.ne',hs.ne']

private theorem eventually_rescaled_laplace_le_quarter {P : ProbabilityMeasure ℝ}
    (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) {c : ℝ}
    (h : Tendsto (fun s : ℝ ↦ Real.log (realProbabilityLaplace P (s^2))/s) atTop (𝓝 (-c)))
    {r k : ℝ} (hr : 0 < r) (hk : k-c*r+c < 0) :
    ∀ᶠ s : ℝ in atTop,
      Real.exp (k*s)*realProbabilityLaplace P ((r*s)^2) ≤ realProbabilityLaplace P (s^2)/4 := by
  let L := realProbabilityLaplace P
  let F (s : ℝ) := k*s+Real.log (L ((r*s)^2))-Real.log (L (s^2))
  have hR := tendsto_log_probabilityLaplace_sq_rescaled_div_atTop h hr
  have hD : Tendsto (fun s : ℝ ↦ F s/s) atTop (𝓝 (k-c*r+c)) := by
    have h' := (hR.const_add k).sub h
    have he : k+(-c)*r-(-c) = k-c*r+c := by ring
    rw [he] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    change k+Real.log (L ((r*s)^2))/s-Real.log (L (s^2))/s = _
    unfold F
    field_simp [hs.ne']
  let z := (k-c*r+c)/2
  have hz : z < 0 := by unfold z; linarith
  have hz' : k-c*r+c < z := by unfold z; linarith
  have hLe : ∀ᶠ s : ℝ in atTop, F s ≤ z*s := by
    filter_upwards [hD.eventually (gt_mem_nhds hz'),eventually_gt_atTop (0:ℝ)] with s he hs
    exact ((div_lt_iff₀ hs).mp he).le
  have hAt : Tendsto F atTop atBot :=
    tendsto_atBot_mono' _ hLe (tendsto_id.const_mul_atTop_of_neg hz)
  have hSmall := (Real.tendsto_exp_atBot.comp hAt).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [hSmall] with s hs
  have h₀ := realProbabilityLaplace_pos P hP (sq_nonneg s)
  have h₁ := realProbabilityLaplace_pos P hP (sq_nonneg (r*s))
  have he : Real.exp (F s)*L (s^2) = Real.exp (k*s)*L ((r*s)^2) := by
    unfold F L
    rw [Real.exp_sub,Real.exp_add,Real.exp_log h₀,Real.exp_log h₁,div_mul_cancel₀ _ h₀.ne']
  change Real.exp (F s) < 1/4 at hs
  rw [← he]
  exact (mul_le_mul_of_nonneg_right hs.le h₀.le).trans_eq (by ring)

set_option maxHeartbeats 4500000 in
theorem eventually_measureReal_Iic_ge_exp_mul_probabilityLaplace
    {P : ProbabilityMeasure ℝ} (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) {c : ℝ}
    (h : Tendsto (fun s : ℝ ↦ Real.log (realProbabilityLaplace P (s^2))/s) atTop (𝓝 (-c)))
    {a b : ℝ} (ha : 0 < a) (ha' : a < c/2) (hb : c/2 < b) :
    ∀ᶠ s : ℝ in atTop,
      Real.exp (a*s)*realProbabilityLaplace P (s^2)/2 ≤ (P : Measure ℝ).real (Iic (b/s)) := by
  let μ := (P : Measure ℝ)
  let L := realProbabilityLaplace P
  let r := c/(2*a)
  let q := c/(2*b)
  let k₁ := (r^2-1)*a
  let k₂ := (q^2-1)*b
  have hc : 0 < c := by linarith
  have hb₀ : 0 < b := by linarith
  have hR : 1 < r := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hQ₀ : 0 < q := by unfold q; positivity
  have hQ : q < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hrA : r*a = c/2 := by unfold r; field_simp [ha.ne']
  have hqB : q*b = c/2 := by unfold q; field_simp [hb₀.ne']
  have hk₁ : k₁-c*r+c < 0 := by
    have hNeg := mul_neg_of_pos_of_neg (sub_pos.mpr hR) (show (r+1)*a-c < 0 by nlinarith only [ha',hrA])
    convert hNeg using 1
    unfold k₁
    ring
  have hk₂ : k₂-c*q+c < 0 := by
    have hNeg := mul_neg_of_neg_of_pos (sub_neg.mpr hQ) (show 0 < (q+1)*b-c by nlinarith only [hb,hqB])
    convert hNeg using 1
    unfold k₂
    ring
  have hL := eventually_rescaled_laplace_le_quarter hP h (zero_lt_one.trans hR) hk₁
  have hU := eventually_rescaled_laplace_le_quarter hP h hQ₀ hk₂
  filter_upwards [hL,hU,eventually_gt_atTop (0:ℝ)] with s hL hU hs
  let F (x : ℝ) := Real.exp (-(s^2)*x)
  let J := Ioc (a/s) (b/s)
  have hI : Integrable F μ := integrable_exp_neg_mul_probability_of_nonnegative P hP (sq_nonneg s)
  have hab : a/s ≤ b/s := div_le_div_of_nonneg_right (ha'.le.trans hb.le) hs.le
  have hLeft : (∫ x in Iic (a/s), F x ∂μ) ≤ L (s^2)/4 := by
    refine (setIntegral_laplace_le_rescaled_laplace P hP measurableSet_Iic
      (sq_nonneg s) (sq_nonneg (r*s)) (a:=k₁*s) ?_).trans hL
    intro x hx
    have he : x*s ≤ a := (le_div_iff₀ hs).mp hx
    have hn : 0 ≤ r^2-1 := by nlinarith [hR]
    have hh := mul_le_mul_of_nonneg_left he (mul_nonneg hn hs.le)
    unfold k₁
    nlinarith only [hh]
  have hRight : (∫ x in Ioi (b/s), F x ∂μ) ≤ L (s^2)/4 := by
    refine (setIntegral_laplace_le_rescaled_laplace P hP measurableSet_Ioi
      (sq_nonneg s) (sq_nonneg (q*s)) (a:=k₂*s) ?_).trans hU
    intro x hx
    have he : b < x*s := (div_lt_iff₀ hs).mp hx
    have hn : q^2-1 ≤ 0 := by nlinarith [hQ,hQ₀]
    have hh := mul_le_mul_of_nonpos_left he.le (mul_nonpos_of_nonpos_of_nonneg hn hs.le)
    unfold k₂
    nlinarith only [hh]
  have hMid : L (s^2)/2 ≤ ∫ x in J, F x ∂μ := by
    have h₁ := integral_add_compl (μ:=μ) (measurableSet_Iic (a:=b/s)) hI
    rw [compl_Iic,← Iic_union_Ioc_eq_Iic hab,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hI.integrableOn hI.integrableOn] at h₁
    change (∫ x in Iic (a/s), F x ∂μ)+(∫ x in J, F x ∂μ)+(∫ x in Ioi (b/s), F x ∂μ) =
      L (s^2) at h₁
    linarith
  have hUpper : (∫ x in J, F x ∂μ) ≤ Real.exp (-(a*s))*μ.real (Iic (b/s)) := by
    calc
      _ ≤ ∫ _x in J, Real.exp (-(a*s)) ∂μ := by
        refine setIntegral_mono_on hI.integrableOn (integrable_const _).integrableOn measurableSet_Ioc fun x hx ↦ ?_
        have hA : a < x*s := (div_lt_iff₀ hs).mp hx.1
        have hm := mul_le_mul_of_nonneg_right hA.le hs.le
        apply Real.exp_le_exp.mpr
        nlinarith only [hm]
      _ = Real.exp (-(a*s))*μ.real J := by rw [setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono Ioc_subset_Iic_self) (Real.exp_pos _).le
  have hBoth := mul_le_mul_of_nonneg_left (hMid.trans hUpper) (Real.exp_pos (a*s)).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hBoth
  exact (show Real.exp (a*s)*L (s^2)/2 = Real.exp (a*s)*(L (s^2)/2) by ring) ▸ hBoth

end NHBandPoisson
