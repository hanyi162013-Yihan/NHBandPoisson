module

public import NHBandPoisson.CrossoverConeAmbientBridgeConditioning
public import NHBandPoisson.CrossoverConeFreePathHeatTransition
public import NHBandPoisson.CrossoverConeHeatDensityContinuity

/-! Conditioning a free cone path on a terminal window gives a mixture
of heat density ratios against the conditioned terminal distribution. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Q[" k "]" => C(unitInterval,M[k])

@[expose] def crossoverConeBridgeHeatObservable (k : ℕ) (S R T : ℝ) (f : M[k+1] → ℝ≥0∞) (Q : M[k+1]) :
    ℝ≥0∞ :=
  (∫⁻ P, crossoverConeHeatTransitionDensity k R P Q * f P.val
    ∂crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1]))) /
    crossoverConeIdentityHeatDensity k T Q

theorem measurable_crossoverConeBridgeHeatObservable (k : ℕ) (S R T : ℝ)
    (f : M[k+1] → ℝ≥0∞) (hf : Measurable f) :
    Measurable (crossoverConeBridgeHeatObservable k S R T f) := by
  let μ := crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1]))
  have h : Measurable (fun p : P[k+1] × M[k+1] ↦ crossoverConeHeatTransitionDensity k R p.1 p.2 * f p.1.val) :=
    (measurable_crossoverConeHeatTransitionDensity_joint k R).mul
      (hf.comp (measurable_subtype_coe.comp measurable_fst))
  exact (h.lintegral_prod_left' (μ := μ)).div (measurable_crossoverConeIdentityHeatDensity k T)

theorem measurable_crossoverConeHeatTransitionDensity_left (k : ℕ) (R : ℝ) (Q : M[k+1]) :
    Measurable (fun P : P[k+1] ↦ crossoverConeHeatTransitionDensity k R P Q) := by
  let e (P : P[k+1]) : P[k+1] × M[k+1] := (P,Q)
  have he : Measurable e := measurable_id.prodMk measurable_const
  let f (p : P[k+1] × M[k+1]) := crossoverConeHeatTransitionDensity k R p.1 p.2
  have hf : Measurable f := measurable_crossoverConeHeatTransitionDensity_joint k R
  change Measurable (f ∘ e)
  exact hf.comp he

set_option maxHeartbeats 2600000 in
theorem lintegral_crossoverFreeWeylConePathLaw_terminalWindow_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1)
    (f : M[k+1] → ℝ≥0∞) (hf : Measurable f) (W : Set M[k+1]) (hW : MeasurableSet W) :
    let S := T*((u:ℝ)-0)
    let R := T*(1-(u:ℝ))
    let E := (fun p : Q[k+1] ↦ p 1) ⁻¹' W
    (∫⁻ p in E, f (p u) ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])) =
      ∫⁻ Q in W, crossoverConeBridgeHeatObservable k S R T f Q
        ∂(crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]) := by
  intro S R E
  let μ := crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1]))
  let ρ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  let ν := crossoverConeInvariantVolume k
  let D := crossoverConeIdentityHeatDensity k T
  let J (p : M[k+1] × M[k+1]) := (Prod.snd ⁻¹' W).indicator (f ∘ Prod.fst) p
  let K (p : P[k+1] × M[k+1]) := crossoverConeHeatTransitionDensity k R p.1 p.2 * J (p.1.val,p.2)
  have hE : MeasurableSet E := hW.preimage (continuous_eval_const (1:unitInterval)).measurable
  have hJ : Measurable J := (hf.comp measurable_fst).indicator (hW.preimage measurable_snd)
  have hK : Measurable K := (measurable_crossoverConeHeatTransitionDensity_joint k R).mul
    (hJ.comp (measurable_subtype_coe.prodMap measurable_id))
  have hD : Measurable D := measurable_crossoverConeIdentityHeatDensity k T
  have hρ : ρ = ν.withDensity D := by
    unfold ρ ν D
    rw [crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw hT k]
    exact crossoverConeIdentityHeatOrbitalLaw_eq_withDensity hT k
  have hIndicator : (fun p : Q[k+1] ↦ J (p u,p 1)) = E.indicator (fun p ↦ f (p u)) := by
    funext p
    rfl
  have hSwap : Measurable (fun p : P[k+1] × M[k+1] ↦ K p / D p.2) :=
    hK.div (hD.comp measurable_snd)
  rw [← lintegral_indicator hE,← hIndicator,lintegral_crossoverFreeWeylConePathLaw_pair_terminal_heat hT k u hu₀ hu₁ J hJ]
  change (∫⁻ P, ∫⁻ Q, K (P,Q) ∂ν ∂μ) = _
  calc
    _ = ∫⁻ P, ∫⁻ Q, K (P,Q)/D Q ∂ρ ∂μ := by
      apply lintegral_congr
      intro P
      have hMeas : Measurable (fun Q ↦ K (P,Q)/D Q) := hSwap.comp (measurable_const.prodMk measurable_id)
      rw [hρ,lintegral_withDensity_eq_lintegral_mul _ hD hMeas]
      apply lintegral_congr
      intro Q
      have hD₀ : D Q≠0 := (crossoverConeIdentityHeatDensity_pos hT k Q).ne'
      have hDtop : D Q≠⊤ := crossoverConeIdentityHeatDensity_ne_top hT k Q
      change K (P,Q) = D Q * (K (P,Q)/D Q)
      symm
      rw [ENNReal.div_eq_inv_mul,← mul_assoc,ENNReal.mul_inv_cancel hD₀ hDtop,one_mul]
    _ = ∫⁻ Q, ∫⁻ P, K (P,Q)/D Q ∂μ ∂ρ :=
      lintegral_lintegral_swap (f := fun P Q ↦ K (P,Q)/D Q) hSwap.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator hW]
      apply lintegral_congr
      intro Q
      by_cases hQ : Q∈W
      · rw [Set.indicator_of_mem hQ]
        have hIn (P : P[k+1]) : (P.val,Q) ∈ Prod.snd ⁻¹' W := hQ
        simp only [K,J,Set.indicator_of_mem (hIn _),Function.comp_apply,
          crossoverConeBridgeHeatObservable,ENNReal.div_eq_inv_mul]
        exact lintegral_const_mul _ ((measurable_crossoverConeHeatTransitionDensity_left k R Q).mul
          (hf.comp measurable_subtype_coe))
      · have hZero : ∀ P, K (P,Q) = 0 := by
          intro P
          unfold K J
          rw [Set.indicator_of_notMem (show (P.val,Q) ∉ Prod.snd ⁻¹' W from hQ),mul_zero]
        simp only [Set.indicator_of_notMem hQ,hZero,ENNReal.zero_div,lintegral_zero]

end NHBandPoisson
