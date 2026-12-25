module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A scaled log difference between positive quantities determines
the corresponding scaled difference of the quantities themselves. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_mul_sub_of_tendsto_mul_log_sub {ι : Type*} {l : Filter ι}
    {a c : ℝ} (ha : 0 < a) {b s : ι → ℝ}
    (hb : ∀ᶠ i in l, 0 < b i) (hs : ∀ᶠ i in l, s i ≠ 0)
    (hInv : Tendsto (fun i ↦ (s i)⁻¹) l (𝓝 0))
    (h : Tendsto (fun i ↦ s i * (Real.log (b i)-Real.log a)) l (𝓝 c)) :
    Tendsto (fun i ↦ s i*(b i-a)) l (𝓝 (a*c)) := by
  let D (i : ι) := Real.log (b i)-Real.log a
  have hD : Tendsto D l (𝓝 0) := by
    have hp : Tendsto (fun i ↦ (s i*D i)*(s i)⁻¹) l (𝓝 0) := by
      simpa only [mul_zero] using h.mul hInv
    refine hp.congr' ?_
    filter_upwards [hs] with i hi
    rw [mul_right_comm, mul_inv_cancel₀ hi, one_mul]
  have hDS : ContinuousAt (dslope Real.exp 0) 0 :=
    continuousAt_dslope_same.mpr (Real.differentiable_exp.differentiableAt)
  have hE : Tendsto (fun i ↦ dslope Real.exp 0 (D i)) l (𝓝 1) := by
    have he := hDS.tendsto.comp hD
    rw [dslope_same, Real.deriv_exp, Real.exp_zero] at he
    exact he
  have hProd : Tendsto (fun i ↦ a*((s i*D i)*dslope Real.exp 0 (D i))) l (𝓝 (a*c)) := by
    simpa only [mul_one] using (h.mul hE).const_mul a
  refine hProd.congr' ?_
  filter_upwards [hb] with i hi
  have hTerm : D i * dslope Real.exp 0 (D i) = Real.exp (D i)-1 := by
    simpa only [sub_zero, smul_eq_mul, Real.exp_zero] using sub_smul_dslope Real.exp 0 (D i)
  have hB : a*Real.exp (D i) = b i := by
    unfold D
    rw [Real.exp_sub, Real.exp_log hi, Real.exp_log ha]
    field_simp [ha.ne']
  rw [mul_assoc, hTerm, ← mul_left_comm, mul_sub, hB, mul_one]

theorem tendsto_mul_fixed_sub_of_tendsto_mul_log_fixed_sub {ι : Type*} {l : Filter ι}
    {a c : ℝ} (ha : 0 < a) {b s : ι → ℝ}
    (hb : ∀ᶠ i in l, 0 < b i) (hs : ∀ᶠ i in l, s i ≠ 0)
    (hInv : Tendsto (fun i ↦ (s i)⁻¹) l (𝓝 0))
    (h : Tendsto (fun i ↦ s i*(Real.log a-Real.log (b i))) l (𝓝 c)) :
    Tendsto (fun i ↦ s i*(a-b i)) l (𝓝 (a*c)) := by
  have hL : Tendsto (fun i ↦ s i*(Real.log (b i)-Real.log a)) l (𝓝 (-c)) :=
    h.neg.congr fun i ↦ by change -(s i*(Real.log a-Real.log (b i))) = _; ring
  have hT := (tendsto_mul_sub_of_tendsto_mul_log_sub ha hb hs hInv hL).neg
  rw [mul_neg,neg_neg] at hT
  exact hT.congr fun i ↦ by change -(s i*(b i-a)) = _; ring

end NHBandPoisson
