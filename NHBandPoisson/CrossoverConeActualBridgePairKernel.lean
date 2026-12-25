module

public import NHBandPoisson.CrossoverConeBridgePairTimeSlice
public import NHBandPoisson.CrossoverConeHeatBridgeKernel
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! The two-time law of the actual pinned cone bridge is the joint law
obtained by taking the two successive normalized heat bridge transitions. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Q[" k "]" => C(unitInterval,M[k])

set_option maxHeartbeats 1600000 in
theorem compProd_crossoverConeHeatBridgeKernel_eq_withDensity {S R U : ℝ}
    (hR : 0<R) (hU : 0<U) (k : ℕ) (P J : P[k+1]) :
    (crossoverConeHeatBridgeKernel k S (R+U) J P ⊗ₘ crossoverConeHeatBridgeKernel k R U J) =
      (crossoverFreeWeylConeKernel S k P ⊗ₘ crossoverFreeWeylConeKernel R k).withDensity
        (fun p ↦ crossoverConeHeatTransitionDensity k U p.2 J.val /
          crossoverConeHeatTransitionDensity k (S+(R+U)) P J.val) := by
  let μ := crossoverFreeWeylConeKernel S k P
  let K := crossoverFreeWeylConeKernel R k
  let a (Q : P[k+1]) :=
    crossoverConeHeatTransitionDensity k (R+U) Q J.val / crossoverConeHeatTransitionDensity k (S+(R+U)) P J.val
  let b (Q Z : P[k+1]) :=
    crossoverConeHeatTransitionDensity k U Z J.val / crossoverConeHeatTransitionDensity k (R+U) Q J.val
  have ha : Measurable a := (measurable_crossoverConeHeatTransitionDensity_left k (R+U) J.val).div measurable_const
  have hb : Measurable (uncurry b) :=
    ((measurable_crossoverConeHeatTransitionDensity_left k U J.val).comp measurable_snd).div
      ((measurable_crossoverConeHeatTransitionDensity_left k (R+U) J.val).comp measurable_fst)
  have hK : crossoverConeHeatBridgeKernel k R U J = K.withDensity b := by
    ext Q : 1
    rw [crossoverConeHeatBridgeKernel_apply,Kernel.withDensity_apply _ hb]
  have hMarkov : IsMarkovKernel (K.withDensity b) := by
    rw [← hK]
    exact isMarkovKernel_crossoverConeHeatBridgeKernel hR hU k J
  rw [crossoverConeHeatBridgeKernel_apply,hK]
  change (μ.withDensity a ⊗ₘ K.withDensity b) = _
  rw [Measure.withDensity_compProd_withDensity ha hb]
  congr 1
  funext p
  let c := crossoverConeHeatTransitionDensity k (R+U) p.1 J.val
  let d := crossoverConeHeatTransitionDensity k (S+(R+U)) P J.val
  let n := crossoverConeHeatTransitionDensity k U p.2 J.val
  have hc₀ : c≠0 := (crossoverConeIdentityHeatDensity_pos (add_pos hR hU) k _).ne'
  have hct : c≠⊤ := crossoverConeIdentityHeatDensity_ne_top (add_pos hR hU) k _
  change (c/d)*(n/c) = n/d
  simp only [ENNReal.div_eq_inv_mul]
  calc
    _ = (c*c⁻¹)*(d⁻¹*n) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hc₀ hct,one_mul]

theorem map_crossoverPinnedWeylConeBridgeLaw_pair_at_times_heatBridgeKernel
    {T : ℝ} (hT : 0<T) (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw : w<1) :
    let S := T*((u:ℝ)-0)
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    let I := crossoverConeDiagonalState (0:V[k+1])
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦ (p u,p w)) =
      (crossoverConeHeatBridgeKernel k S (R+U) I I ⊗ₘ crossoverConeHeatBridgeKernel k R U I).map
        (Prod.map Subtype.val Subtype.val) := by
  intro S R U I
  let hR : 0<R := mul_pos hT (sub_pos.mpr huw)
  let hU : 0<U := mul_pos hT (sub_pos.mpr hw)
  have hT' : S+(R+U)=T := by unfold S R U; ring
  have hI : I.val = 1 := by
    unfold I crossoverConeDiagonalState
    simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  rw [map_crossoverPinnedWeylConeBridgeLaw_pair_at_times_heat hT k u w hu₀ huw hw,
    compProd_crossoverConeHeatBridgeKernel_eq_withDensity (S := S) hR hU k I I,
    hT',hI,crossoverConeHeatTransitionDensity_identity]
  rfl

end NHBandPoisson
