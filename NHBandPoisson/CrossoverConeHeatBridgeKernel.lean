module

public import NHBandPoisson.CrossoverConeHeatCongruenceSemigroup
public import Mathlib.Probability.Kernel.WithDensity

/-! The heat bridge transition kernel is obtained by tilting each free
row toward the fixed final state. The rows are probabilities and compose
with the remaining bridge time. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k

private theorem crossoverConeHeatTransitionDensity_pos {T : ℝ} (hT : 0<T)
    (k : ℕ) (P : P[k+1]) (Q : M[k+1]) :
    0 < crossoverConeHeatTransitionDensity k T P Q :=
  crossoverConeIdentityHeatDensity_pos hT k _

private theorem crossoverConeHeatTransitionDensity_ne_top {T : ℝ} (hT : 0<T)
    (k : ℕ) (P : P[k+1]) (Q : M[k+1]) :
    crossoverConeHeatTransitionDensity k T P Q ≠ ⊤ :=
  crossoverConeIdentityHeatDensity_ne_top hT k _

def crossoverConeHeatBridgeKernel (k : ℕ) (S R : ℝ) (Q : P[k+1]) : Kernel P[k+1] P[k+1] :=
  (crossoverFreeWeylConeKernel S k).withDensity
    (fun P Z ↦ crossoverConeHeatTransitionDensity k R Z Q.val /
      crossoverConeHeatTransitionDensity k (S+R) P Q.val)

private theorem measurable_crossoverConeHeatBridgeWeight (k : ℕ) (S R : ℝ) (Q : P[k+1]) :
    Measurable (uncurry (fun P Z : P[k+1] ↦ crossoverConeHeatTransitionDensity k R Z Q.val /
      crossoverConeHeatTransitionDensity k (S+R) P Q.val)) :=
  ((measurable_crossoverConeHeatTransitionDensity_left k R Q.val).comp measurable_snd).div
    ((measurable_crossoverConeHeatTransitionDensity_left k (S+R) Q.val).comp measurable_fst)

theorem crossoverConeHeatBridgeKernel_apply (k : ℕ) (S R : ℝ) (P Q : P[k+1]) :
    crossoverConeHeatBridgeKernel k S R Q P =
      (crossoverFreeWeylConeKernel S k P).withDensity
        (fun Z ↦ crossoverConeHeatTransitionDensity k R Z Q.val /
          crossoverConeHeatTransitionDensity k (S+R) P Q.val) :=
  Kernel.withDensity_apply _ (measurable_crossoverConeHeatBridgeWeight k S R Q) P

theorem lintegral_crossoverConeHeatBridgeKernel (k : ℕ) (S R : ℝ) (P Q : P[k+1])
    (f : P[k+1] → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ Z, f Z ∂crossoverConeHeatBridgeKernel k S R Q P) =
      (crossoverConeHeatTransitionDensity k (S+R) P Q.val)⁻¹ *
        ∫⁻ Z, crossoverConeHeatTransitionDensity k R Z Q.val * f Z ∂crossoverFreeWeylConeKernel S k P := by
  unfold crossoverConeHeatBridgeKernel
  rw [Kernel.lintegral_withDensity _ (measurable_crossoverConeHeatBridgeWeight k S R Q) P hf]
  let D := crossoverConeHeatTransitionDensity k (S+R) P Q.val
  let F (Z : P[k+1]) := crossoverConeHeatTransitionDensity k R Z Q.val * f Z
  have hF : Measurable F := (measurable_crossoverConeHeatTransitionDensity_left k R Q.val).mul hf
  change (∫⁻ Z, (crossoverConeHeatTransitionDensity k R Z Q.val / D) * f Z
    ∂crossoverFreeWeylConeKernel S k P) = D⁻¹ * ∫⁻ Z, F Z ∂crossoverFreeWeylConeKernel S k P
  rw [← lintegral_const_mul D⁻¹ hF]
  apply lintegral_congr
  intro Z
  rw [ENNReal.div_eq_inv_mul,mul_assoc]

theorem isMarkovKernel_crossoverConeHeatBridgeKernel {S R : ℝ} (hS : 0<S) (hR : 0<R)
    (k : ℕ) (Q : P[k+1]) : IsMarkovKernel (crossoverConeHeatBridgeKernel k S R Q) := by
  refine ⟨fun P ↦ ⟨?_⟩⟩
  have h := lintegral_crossoverConeHeatBridgeKernel k S R P Q (fun _ ↦ 1) measurable_const
  simp only [lintegral_const,one_mul,mul_one] at h
  rw [lintegral_crossoverConeHeatTransitionDensity_semigroup hS hR k P Q,
    ENNReal.inv_mul_cancel (crossoverConeHeatTransitionDensity_pos (add_pos hS hR) k P Q.val).ne'
      (crossoverConeHeatTransitionDensity_ne_top (add_pos hS hR) k P Q.val)] at h
  exact h

set_option maxHeartbeats 2200000 in
theorem crossoverConeHeatBridgeKernel_semigroup {S R U : ℝ}
    (hS : 0<S) (hR : 0<R) (hU : 0<U) (k : ℕ) (Q : P[k+1]) :
    crossoverConeHeatBridgeKernel k R U Q ∘ₖ crossoverConeHeatBridgeKernel k S (R+U) Q =
      crossoverConeHeatBridgeKernel k (S+R) U Q := by
  apply Kernel.ext_fun
  intro P f hf
  let G (Z : P[k+1]) := ∫⁻ V, f V ∂crossoverConeHeatBridgeKernel k R U Q Z
  let H (V : P[k+1]) := crossoverConeHeatTransitionDensity k U V Q.val * f V
  let D := crossoverConeHeatTransitionDensity k (S+(R+U)) P Q.val
  have hG : Measurable G := hf.lintegral_kernel
  have hH : Measurable H := (measurable_crossoverConeHeatTransitionDensity_left k U Q.val).mul hf
  rw [Kernel.lintegral_comp _ _ P hf]
  change (∫⁻ Z, G Z ∂crossoverConeHeatBridgeKernel k S (R+U) Q P) = _
  rw [lintegral_crossoverConeHeatBridgeKernel k S (R+U) P Q G hG,
    lintegral_crossoverConeHeatBridgeKernel k (S+R) U P Q f hf,add_assoc S R U]
  change D⁻¹ * (∫⁻ Z, crossoverConeHeatTransitionDensity k (R+U) Z Q.val * G Z
    ∂crossoverFreeWeylConeKernel S k P) =
    D⁻¹ * ∫⁻ V, H V ∂crossoverFreeWeylConeKernel (S+R) k P
  congr 1
  calc
    _ = ∫⁻ Z, ∫⁻ V, H V ∂crossoverFreeWeylConeKernel R k Z ∂crossoverFreeWeylConeKernel S k P := by
      apply lintegral_congr
      intro Z
      let c := crossoverConeHeatTransitionDensity k (R+U) Z Q.val
      have hc₀ : c≠0 := (crossoverConeHeatTransitionDensity_pos (add_pos hR hU) k Z Q.val).ne'
      have hct : c≠⊤ := crossoverConeHeatTransitionDensity_ne_top (add_pos hR hU) k Z Q.val
      change c*(∫⁻ V, f V ∂crossoverConeHeatBridgeKernel k R U Q Z) = _
      rw [lintegral_crossoverConeHeatBridgeKernel k R U Z Q f hf]
      change c*(c⁻¹ * ∫⁻ V, H V ∂crossoverFreeWeylConeKernel R k Z) = _
      rw [← mul_assoc,ENNReal.mul_inv_cancel hc₀ hct,one_mul]
    _ = _ := by
      rw [← Kernel.lintegral_comp _ _ P hH,crossoverFreeWeylConeKernel_semigroup hS hR k]

theorem map_crossoverPinnedWeylConeBridgeLaw_at_time_heatBridgeKernel
    {T : ℝ} (hT : 0<T) (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let S := T*((u:ℝ)-0)
    let R := T*(1-(u:ℝ))
    let I := crossoverConeDiagonalState (0:Fin (k+1) → ℝ)
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure C(unitInterval,M[k+1])).map (fun p ↦ p u) =
      (crossoverConeHeatBridgeKernel k S R I I).map Subtype.val := by
  intro S R I
  have hT' : S+R=T := by
    unfold S R
    ring
  have hI : I.val = 1 := by
    unfold I crossoverConeDiagonalState
    simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  rw [map_crossoverPinnedWeylConeBridgeLaw_at_time_heat hT k u hu₀ hu₁,
    crossoverConeHeatBridgeKernel_apply, hT', hI, crossoverConeHeatTransitionDensity_identity]

end NHBandPoisson
