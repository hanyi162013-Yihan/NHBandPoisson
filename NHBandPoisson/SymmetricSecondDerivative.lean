module

public import Mathlib.Analysis.Calculus.Taylor

/-! A symmetric quadratic upper bound implies the corresponding bound
on the second derivative of a twice differentiable directional profile. -/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology

namespace NHBandPoisson

theorem iteratedDeriv_two_le_of_symmetric_upper {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {K : ℝ} (hK : ∀ t, f t+f (-t) ≤ 2*f 0+K*t^2) :
    iteratedDeriv 2 f 0 ≤ K := by
  let a := iteratedDeriv 1 f 0
  let b := iteratedDeriv 2 f 0
  let P (t : ℝ) := f 0+a*t+(b/2)*t^2
  let e (t : ℝ) := f t-P t
  have hP (t : ℝ) : taylorWithinEval f 2 Set.univ 0 t=P t := by
    change taylorWithinEval f (1+1) Set.univ 0 t=P t
    rw [taylorWithinEval_succ]
    have h1 := taylorWithinEval_succ f 0 Set.univ 0 t
    rw [h1]
    norm_num [taylor_within_zero_eval,iteratedDerivWithin_univ,P,a,b,smul_eq_mul]
    ring
  have hT := taylor_isLittleO_univ (x₀ := (0:ℝ)) (n := 2) hf
  have hE : e =o[𝓝 (0:ℝ)] fun t ↦ t^2 := by
    simpa only [hP,sub_zero,e] using hT
  have hNeg : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  have hENeg : (fun t : ℝ ↦ e (-t)) =o[𝓝 (0:ℝ)] fun t ↦ t^2 := by
    have h := hE.comp_tendsto hNeg
    have he : ((fun t : ℝ ↦ t^2) ∘ (fun t ↦ -t)) = (fun t : ℝ ↦ t^2) := by
      funext t
      exact neg_sq t
    rw [he] at h
    exact h
  have hRem : Tendsto (fun t : ℝ ↦ (e t+e (-t))/t^2) (𝓝 0) (𝓝 0) :=
    (hE.add hENeg).tendsto_div_nhds_zero
  have hLim : Tendsto (fun t : ℝ ↦ b+(e t+e (-t))/t^2) (𝓝[≠] 0) (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hRem).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hLim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : t≠0 := ht
  have hq : 0<t^2 := sq_pos_of_ne_zero ht₀
  have he : e t+e (-t)+b*t^2≤K*t^2 := by
    dsimp only [e,P]
    nlinarith only [hK t]
  calc
    _ = (e t+e (-t)+b*t^2)/t^2 := by field_simp [ht₀]; ring
    _ ≤ K := (div_le_iff₀ hq).mpr he

end NHBandPoisson
