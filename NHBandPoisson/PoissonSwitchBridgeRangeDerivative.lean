module

public import NHBandPoisson.PoissonSwitchBridgeRangeIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! The integrated range CDF is differentiable on the positive half-line.
The differentiated Gaussian series converges locally uniformly there. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def switchBridgeRangeDerivativeTerm (n : ℕ) (x : ℝ) : ℝ :=
  (1-4*(((n+1:ℕ):ℝ)*x)^2/poissonSwitchVarianceRate)*
    switchBridgeGaussianKernel (((n+1:ℕ):ℝ)*x)

private theorem hasDerivAt_switchBridgeRangeTerm (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ y*switchBridgeGaussianKernel (((n+1:ℕ):ℝ)*y))
      (switchBridgeRangeDerivativeTerm n x) x := by
  let a := (((n+1:ℕ):ℝ))
  let V := poissonSwitchVarianceRate
  have hX := hasDerivAt_id x
  have hE := (((hX.const_mul a).pow 2).const_mul (-(2:ℝ)/V)).exp
  have he : (fun y : ℝ ↦ Real.exp (-(2:ℝ)/V*(a*y)^2)) =
      (fun y ↦ switchBridgeGaussianKernel (a*y)) := by
    funext y
    unfold switchBridgeGaussianKernel V
    congr 1
    ring
  change HasDerivAt (fun y : ℝ ↦ Real.exp (-(2:ℝ)/V*(a*y)^2)) _ x at hE
  rw [he] at hE
  convert hX.mul hE using 1
  · rfl
  · unfold switchBridgeRangeDerivativeTerm
    change (1-4*(a*x)^2/V)*switchBridgeGaussianKernel (a*x) = _
    simp only [Pi.pow_apply,id_eq]
    rw [show Real.exp (-(2:ℝ)/V*(a*x)^2) = switchBridgeGaussianKernel (a*x) from congrFun he x]
    simp only [Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one,mul_one]
    ring

theorem hasDerivAt_tsum_switchBridgeRangeTerm {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ ∑' n : ℕ, y*switchBridgeGaussianKernel (((n+1:ℕ):ℝ)*y))
      (∑' n : ℕ, switchBridgeRangeDerivativeTerm n x) x := by
  let V := poissonSwitchVarianceRate
  have hV : 0 < V := poissonSwitchVarianceRate_pos
  let t := Ioo (x/2) (2*x)
  let b := 2*(x/2)^2/V
  let K := 4*(2*x)^2/V
  have hb : 0 < b := by unfold b; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  let M (n : ℕ) := (1+K*(((n+1:ℕ):ℝ))^2)*Real.exp (-b*(((n+1:ℕ):ℝ)))
  have hBase : Summable (fun n : ℕ ↦ switchBridgeGaussianKernel (((n+1:ℕ):ℝ)*x)) :=
    (summable_nat_add_iff (f:=fun n : ℕ ↦ switchBridgeGaussianKernel ((n:ℝ)*x)) 1).mpr
      (summable_switchBridgeGaussianKernel_nat_mul hx)
  have hSM : Summable M := by
    have h0 : Summable (fun n : ℕ ↦ Real.exp (-b*(n:ℝ))) := by
      simpa only [pow_zero,one_mul] using Real.summable_pow_mul_exp_neg_nat_mul 0 hb
    have h2 := (Real.summable_pow_mul_exp_neg_nat_mul 2 hb).mul_left K
    apply (summable_nat_add_iff
      (f:=fun n : ℕ ↦ (1+K*(n:ℝ)^2)*Real.exp (-b*(n:ℝ))) 1).mpr
    refine (h0.add h2).congr fun n ↦ ?_
    ring
  have hB (n : ℕ) (y : ℝ) (hy : y ∈ t) : ‖switchBridgeRangeDerivativeTerm n y‖ ≤ M n := by
    let a := (((n+1:ℕ):ℝ))
    have ha : 0 ≤ a := by unfold a; positivity
    have h1 : 1 ≤ a := by unfold a; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hy0 : 0 ≤ y := (by linarith [hy.1] : 0 < y).le
    have ht : y ≤ 2*x := hy.2.le
    have hl : x/2 ≤ y := hy.1.le
    have hQ : (a*y)^2 ≤ (a*(2*x))^2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr (mul_le_mul_of_nonneg_left ht ha)
    have hR : 4*(a*y)^2/V ≤ K*a^2 := by
      calc
        _ ≤ 4*(a*(2*x))^2/V :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) hV.le
        _ = _ := by unfold K; ring
    have hPos : 0 ≤ 4*(a*y)^2/V := by positivity
    have hAbs : |1-4*(a*y)^2/V| ≤ 1+K*a^2 :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    have hGauss : switchBridgeGaussianKernel (a*y) ≤ Real.exp (-b*a) := by
      calc
        _ ≤ switchBridgeGaussianKernel (a*(x/2)) :=
          switchBridgeGaussianKernel_le_of_le (by positivity) (mul_le_mul_of_nonneg_left hl ha)
        _ = Real.exp (-b*a^2) := by unfold switchBridgeGaussianKernel b V; congr 1; ring
        _ ≤ _ := Real.exp_monotone (mul_le_mul_of_nonpos_left
          (by nlinarith [mul_nonneg ha (sub_nonneg.mpr h1)] : a ≤ a^2) (neg_nonpos.mpr hb.le))
    unfold switchBridgeRangeDerivativeTerm
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (switchBridgeGaussianKernel_nonneg _)]
    exact mul_le_mul hAbs hGauss (switchBridgeGaussianKernel_nonneg _) (by positivity)
  have hxT : x ∈ t := ⟨by linarith,by linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected hSM isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n y _ ↦ hasDerivAt_switchBridgeRangeTerm n y) hB hxT (hBase.mul_left x) hxT

end NHBandPoisson.PlanarPoissonSample
