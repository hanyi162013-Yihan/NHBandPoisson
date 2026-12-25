module

public import NHBandPoisson.ReciprocalMinimumGumbel
public import NHBandPoisson.RareEventSurvivalExpansion

/-! A first-order small-value correction determines the logarithmic
rate of convergence of the reciprocal minimum to its Gumbel law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_reciprocalMinimumLogScale_div_atTop {C : ℝ} (hC : 0 < C) (t : ℝ) :
    Tendsto (fun W : ℕ ↦ (t+Real.log (C*(W:ℝ)))/(W:ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA := (tendsto_inv_atTop_zero.comp hN).const_mul (t+Real.log C)
  have hB := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hN
  have h := hA.add hB
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with W hW
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  change (t+Real.log C)*(W:ℝ)⁻¹+Real.log (W:ℝ)/(W:ℝ) =
    (t+Real.log (C*(W:ℝ)))/(W:ℝ)
  rw [Real.log_mul hC.ne' hW'.ne',div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem tendsto_scaled_mul_measureReal_Iic_reciprocalMinimumThreshold {μ : Measure ℝ}
    {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*μ.real (Iic x)-C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 κ)) (t : ℝ) :
    Tendsto (fun W : ℕ ↦ (t+Real.log (C*(W:ℝ)))*
      ((W:ℝ)*μ.real (Iic (reciprocalMinimumThreshold β C t W))-Real.exp (-t))) atTop
      (𝓝 (β*Real.exp (-t)/C*κ)) := by
  let r (W : ℕ) := t+Real.log (C*(W:ℝ))
  let θ := reciprocalMinimumThreshold β C t
  let a := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have h := (hSlope.comp (tendsto_reciprocalMinimumThreshold_nhdsGT_zero hβ hC t)).const_mul (β*a/C)
  refine h.congr' ?_
  filter_upwards [(tendsto_reciprocalMinimumLogScale_atTop hC t).eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with W hR hW
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hR' : 0 < r W := hR
  have he : β/θ W = r W := by
    change β/(β/r W) = r W
    field_simp [hβ.ne',hR'.ne']
  have hExp : Real.exp (β/θ W) = C*(W:ℝ)/a := by
    rw [he,show r W = t+Real.log (C*(W:ℝ)) from rfl,Real.exp_add,
      Real.exp_log (mul_pos hC hW')]
    unfold a
    rw [Real.exp_neg,div_inv_eq_mul,mul_comm]
  change β*a/C*((Real.exp (β/θ W)*μ.real (Iic (θ W))-C)/θ W) =
    r W*((W:ℝ)*μ.real (Iic (θ W))-a)
  rw [hExp]
  change β*a/C*((C*(W:ℝ)/a*μ.real (Iic (θ W))-C)/(β/r W)) =
    r W*((W:ℝ)*μ.real (Iic (θ W))-a)
  field_simp [hC.ne',hβ.ne',ha.ne',hR'.ne']

theorem tendsto_scaled_real_centeredReciprocalMinimumLaw_Iic_sub_gumbel {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 < x) (hAtom : ∀ x, μ {x} = 0)
    {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*μ.real (Iic x)) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*μ.real (Iic x)-C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 κ)) (t : ℝ) :
    Tendsto (fun W : ℕ ↦ (t+Real.log (C*(W:ℝ)))*
      ((centeredReciprocalMinimumLaw μ β C W : Measure ℝ).real (Iic t)-Real.exp (-Real.exp (-t)))) atTop
      (𝓝 (-(β*Real.exp (-t)/C*κ)*Real.exp (-Real.exp (-t)))) := by
  let p (W : ℕ) := μ.real (Iic (reciprocalMinimumThreshold β C t W))
  have hp : ∀ᶠ W : ℕ in atTop, p W ∈ Icc (0:ℝ) 1 :=
    Eventually.of_forall fun W ↦ ⟨measureReal_nonneg,
      (measureReal_mono (μ:=μ) (subset_univ (Iic (reciprocalMinimumThreshold β C t W)))).trans_eq probReal_univ⟩
  have hR := tendsto_reciprocalMinimumLogScale_atTop hC t
  have h := tendsto_scaled_survival_pow_sub_limit hp (hR.eventually_ge_atTop 0)
    (tendsto_reciprocalMinimumLogScale_div_atTop hC t)
    (tendsto_mul_measureReal_Iic_reciprocalMinimumThreshold hβ hC hTail t)
    (tendsto_scaled_mul_measureReal_Iic_reciprocalMinimumThreshold hβ hC hSlope t)
  refine h.congr' ?_
  filter_upwards [hR.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with W hR hW
  rw [real_centeredReciprocalMinimumLaw_Iic_of_no_atom hμ hW t hR (hAtom _)]
  rfl

end NHBandPoisson
