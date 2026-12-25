module

public import NHBandPoisson.GinibreOutsideChartSourceIntegral
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! In the absolute chart exclusions, the radius majorant and the
geometric source radius may differ at the microscopic scale. Their
normalizations are compatible with exponential suppression in width. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem exists_ginibreOutsideChart_microscopic_radius_absorbed
    {c C R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (k b : ℕ) (hk : 0 < k) :
    ∃ η W₀ : ℝ, 0 < η ∧ 1 ≤ W₀ ∧
      ∀ {W L e : ℝ}, W₀ ≤ W → 1 ≤ L → L/W ≤ η → 0 ≤ e →
      ∀ (a : ℂ) (z : Fin k → ℂ), ‖a‖ ≤ 1 →
      let ρ := R/Real.sqrt (W*L)
      e ≤ ‖a‖+ρ → (∀ i, ‖z i-a‖ ≤ ρ) →
      Real.exp (-c*W+C*L+(k:ℝ)*(W*L)*(e^2-ginibreSchurGeometricSquaredRadius z))*(W*L)^b ≤ W⁻¹ := by
  let g (x : ℝ) := C*x+4*(k:ℝ)*R*Real.sqrt x
  have hg : Continuous g := by unfold g; fun_prop
  have hg₀ : g 0 = 0 := by simp [g]
  have hgSmall : ∀ᶠ x : ℝ in 𝓝 0, g x < c/2 := by
    have h := hg.continuousAt.tendsto (x := 0)
    rw [hg₀] at h
    exact h.eventually (Iio_mem_nhds (half_pos hc))
  obtain ⟨r,hr,hrg⟩ := Metric.eventually_nhds_iff_ball.mp hgSmall
  let η := min 1 (r/2)
  have hη : 0 < η := lt_min zero_lt_one (half_pos hr)
  let m := 2*b+1
  let d := c/4
  have hd : 0 < d := by unfold d; positivity
  have hDecay : Tendsto (fun w : ℝ ↦ w^m*Real.exp (-d*w)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (tendsto_id.const_mul_atTop hd)).const_mul (d⁻¹^m)
    have he (w : ℝ) : d⁻¹^m*((d*w)^m*Real.exp (-(d*w))) = w^m*Real.exp (-d*w) := by
      rw [← mul_assoc,← mul_pow,← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul,neg_mul]
    simpa only [Function.comp_apply,id_eq,he,mul_zero] using h
  obtain ⟨w₀,hw₀⟩ := eventually_atTop.mp (hDecay.eventually (Iio_mem_nhds zero_lt_one))
  let W₀ := max 1 (max w₀ (8*(k:ℝ)*R^2/c))
  refine ⟨η,W₀,hη,le_max_left _ _,?_⟩
  intro W L e hW₀ hL hRatio he a z ha ρ heA hz
  have hW₁ : 1 ≤ W := (le_max_left _ _).trans hW₀
  have hW : 0 < W := zero_lt_one.trans_le hW₁
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let N := W*L
  let u := L/W
  have hN : 0 < N := mul_pos hW hL'
  have hu : 0 < u := div_pos hL' hW
  have hρ : 0 ≤ ρ := div_nonneg hR (Real.sqrt_nonneg _)
  have hu₁ : u ≤ 1 := hRatio.trans (min_le_left _ _)
  have hLW : L ≤ W := by simpa only [one_mul] using (div_le_iff₀ hW).mp hu₁
  have huBall : u ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hu.le]
    exact (hRatio.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  have hgU : g u ≤ c/2 := (hrg u huBall).le
  have hGeo := neg_le_of_abs_le (abs_ginibreSchurGeometricSquaredRadius_sub_le hk z a hρ hz)
  have heSq := pow_le_pow_left₀ he heA 2
  have hGap : e^2 - ginibreSchurGeometricSquaredRadius z ≤ 4*ρ+2*ρ^2 := by
    nlinarith only [heSq,hGeo,mul_nonneg hρ (sub_nonneg.mpr ha)]
  have hNρ : N*ρ = R*Real.sqrt N := by
    have hS : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    change N*(R/Real.sqrt N) = _
    rw [← mul_div_assoc,mul_comm N R,mul_div_assoc,
      show N/Real.sqrt N=Real.sqrt N by
        apply (div_eq_iff hS.ne').mpr
        rw [← pow_two,Real.sq_sqrt hN.le]]
  have hNρ₂ : N*ρ^2 = R^2 := by
    change N*(R/Real.sqrt N)^2 = R^2
    rw [div_pow,Real.sq_sqrt hN.le,mul_comm N,div_mul_cancel₀ _ hN.ne']
  have hS : Real.sqrt N = W*Real.sqrt u := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hN.le,mul_pow,Real.sq_sqrt hu.le]
    unfold N u
    field_simp
  have hExpCost :
      C*L+(k:ℝ)*N*(e^2-ginibreSchurGeometricSquaredRadius z) ≤ W*g u+2*(k:ℝ)*R^2 := by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hGap (by positivity))).trans_eq ?_
    have hCL : C*L=W*(C*u) := by unfold u; field_simp
    rw [hCL,mul_assoc,mul_add,← mul_assoc N 4,mul_comm N 4,mul_assoc 4 N,hNρ,
      ← mul_assoc N 2,mul_comm N 2,mul_assoc 2 N,hNρ₂,hS]
    unfold g
    ring
  have hWidth : 8*(k:ℝ)*R^2/c ≤ W :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hW₀)
  have hConstant : 2*(k:ℝ)*R^2 ≤ c/4*W := by
    have h := (div_le_iff₀ hc).mp hWidth
    nlinarith only [h]
  have hExp : -c*W+C*L+(k:ℝ)*N*(e^2-ginibreSchurGeometricSquaredRadius z) ≤ -d*W := by
    have h := mul_le_mul_of_nonneg_left hgU hW.le
    unfold d
    linarith only [hExpCost,h,hConstant]
  have hPow : (W*L)^b ≤ W^(2*b) := by
    refine (pow_le_pow_left₀ hN.le (mul_le_mul_of_nonneg_left hLW hW.le) b).trans_eq ?_
    rw [← pow_two,← pow_mul]
  refine (mul_le_mul (Real.exp_le_exp.mpr hExp) hPow (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← one_div]
  apply (le_div_iff₀ hW).mpr
  have hSmall := (hw₀ W ((le_max_left _ _).trans ((le_max_right _ _).trans hW₀))).le
  change W^m*Real.exp (-d*W) ≤ 1 at hSmall
  unfold m at hSmall
  rw [pow_succ] at hSmall
  calc
    _ = W^(2*b)*W*Real.exp (-d*W) := by ring
    _ ≤ 1 := hSmall

end NHBandPoisson
