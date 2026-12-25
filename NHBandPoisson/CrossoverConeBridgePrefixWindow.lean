module

public import NHBandPoisson.CrossoverConeFreePathPrefixHeat
public import NHBandPoisson.CrossoverConeBridgeTimeSlice

/-! A terminal-window conditioning formula for test functions of the
whole cone path prefix, with continuity in the terminal state. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Q[" k "]" => C(unitInterval,M[k])

@[expose] def crossoverConeBridgePrefixObservable (k : ℕ) {S : ℝ} (hS : 0<S) (R T : ℝ)
    (f : Q[k+1] → ℝ≥0∞) (A : M[k+1]) : ℝ≥0∞ :=
  (∫⁻ p, crossoverConeHeatTransitionDensity k R (crossoverPositiveConeLift (p 1)) A * f p
    ∂(crossoverFreeWeylConePathLaw hS k : Measure Q[k+1])) / crossoverConeIdentityHeatDensity k T A

private theorem measurable_crossoverConeBridgePrefixEndpoint (k : ℕ) :
    Measurable (fun p : Q[k+1] ↦ crossoverPositiveConeLift (p 1)) :=
  (measurable_crossoverPositiveConeLift (k+1)).comp (continuous_eval_const (1:unitInterval)).measurable

private theorem measurable_crossoverConeBridgePrefixHeatIntegrand (k : ℕ) (R : ℝ)
    (f : Q[k+1] → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun q : Q[k+1] × M[k+1] ↦
      crossoverConeHeatTransitionDensity k R (crossoverPositiveConeLift (q.1 1)) q.2 * f q.1) :=
  ((measurable_crossoverConeHeatTransitionDensity_joint k R).comp
    ((measurable_crossoverConeBridgePrefixEndpoint k).prodMap measurable_id)).mul (hf.comp measurable_fst)

theorem measurable_crossoverConeBridgePrefixObservable (k : ℕ) {S : ℝ} (hS : 0<S) (R T : ℝ)
    (f : Q[k+1] → ℝ≥0∞) (hf : Measurable f) :
    Measurable (crossoverConeBridgePrefixObservable k hS R T f) :=
  ((measurable_crossoverConeBridgePrefixHeatIntegrand k R f hf).lintegral_prod_left'
    (μ := (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1]))).div
      (measurable_crossoverConeIdentityHeatDensity k T)

set_option maxHeartbeats 3200000 in
theorem lintegral_crossoverFreeWeylConePathLaw_prefix_terminalWindow_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1)
    (f : Q[k+1] → ℝ≥0∞) (hf : Measurable f) (W : Set M[k+1]) (hW : MeasurableSet W) :
    let R := T*(1-(u:ℝ))
    let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    let E := (fun p : Q[k+1] ↦ p 1) ⁻¹' W
    (∫⁻ p in E, f (crossoverConeAffinePrefix (k+1) u p)
      ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])) =
      ∫⁻ A in W, crossoverConeBridgePrefixObservable k hS R T f A
        ∂(crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]) := by
  intro R hS E
  let μ₀ := (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])
  let μ := (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1])
  let ρ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  let ν := crossoverConeInvariantVolume k
  let D := crossoverConeIdentityHeatDensity k T
  let L (p : Q[k+1]) := crossoverPositiveConeLift (p 1)
  let J (q : Q[k+1] × M[k+1]) := W.indicator (fun _ ↦ f q.1) q.2
  let K (q : Q[k+1] × M[k+1]) := crossoverConeHeatTransitionDensity k R (L q.1) q.2 * J q
  let G (q : Q[k+1] × M[k+1]) := K q / D q.2
  have hE : MeasurableSet E := hW.preimage (continuous_eval_const (1:unitInterval)).measurable
  have hJ : Measurable J := (hf.comp measurable_fst).indicator (hW.preimage measurable_snd)
  have hD : Measurable D := measurable_crossoverConeIdentityHeatDensity k T
  have hK : Measurable K := ((measurable_crossoverConeHeatTransitionDensity_joint k R).comp
    ((measurable_crossoverConeBridgePrefixEndpoint k).prodMap measurable_id)).mul hJ
  have hG : Measurable G := hK.div (hD.comp measurable_snd)
  have hρ : ρ = ν.withDensity D := by
    unfold ρ
    rw [crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw hT k]
    exact crossoverConeIdentityHeatOrbitalLaw_eq_withDensity hT k
  have hBefore : (∫⁻ p in E, f (crossoverConeAffinePrefix (k+1) u p) ∂μ₀) =
      ∫⁻ p, J (crossoverConeAffinePrefix (k+1) u p,p 1) ∂μ₀ := by
    rw [← lintegral_indicator hE]
    rfl
  rw [hBefore,lintegral_crossoverFreeWeylConePathLaw_prefix_terminal_heat hT k u hu₀ hu₁ J hJ]
  change (∫⁻ p, ∫⁻ A, K (p,A) ∂ν ∂μ) = _
  have hReweight (p : Q[k+1]) : (∫⁻ A, K (p,A) ∂ν) = ∫⁻ A, G (p,A) ∂ρ := by
    have hMeas : Measurable (fun A ↦ G (p,A)) := hG.comp (measurable_const.prodMk measurable_id)
    rw [hρ,lintegral_withDensity_eq_lintegral_mul _ hD hMeas]
    apply lintegral_congr
    intro A
    change K (p,A) = D A * (K (p,A)/D A)
    symm
    rw [ENNReal.div_eq_inv_mul,← mul_assoc,
      ENNReal.mul_inv_cancel (crossoverConeIdentityHeatDensity_pos hT k A).ne'
        (crossoverConeIdentityHeatDensity_ne_top hT k A),one_mul]
  simp_rw [hReweight]
  calc
    _ = ∫⁻ A, ∫⁻ p, G (p,A) ∂μ ∂ρ := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator hW]
      apply lintegral_congr
      intro A
      by_cases hA : A∈W
      · rw [Set.indicator_of_mem hA]
        let Z (p : Q[k+1]) := crossoverConeHeatTransitionDensity k R (L p) A * f p
        have hZ : Measurable Z := ((measurable_crossoverConeHeatTransitionDensity_left k R A).comp
          (measurable_crossoverConeBridgePrefixEndpoint k)).mul hf
        have hEq (p : Q[k+1]) : G (p,A) = (D A)⁻¹ * Z p := by
          unfold G K J Z
          rw [Set.indicator_of_mem hA,ENNReal.div_eq_inv_mul]
        simp_rw [hEq,lintegral_const_mul _ hZ]
        exact ENNReal.div_eq_inv_mul.symm
      · have hEq (p : Q[k+1]) : G (p,A) = 0 := by
          simp [G,K,J,hA]
        simp [hEq,Set.indicator_of_notMem hA]

set_option maxHeartbeats 2300000 in
theorem continuousOn_crossoverConeBridgePrefixObservable {S R T : ℝ}
    (hS : 0<S) (hR : 0<R) (hT : 0<T) (k : ℕ) (f : Q[k+1] →ᵇ NNReal) :
    ContinuousOn (crossoverConeBridgePrefixObservable k hS R T (fun p ↦ (f p : ℝ≥0∞)))
      {Q | Q.PosDef} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let μ := (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1])
  let L (p : Q[k+1]) := crossoverPositiveConeLift (p 1)
  let g (p : Q[k+1]) : ℝ≥0∞ := f p
  let F (A : P[k+1]) (p : Q[k+1]) := crossoverConeHeatTransitionDensity k R (L p) A.val * g p
  let B : ℝ≥0∞ := crossoverConeIdentityHeatDensity k R 1 * ↑(nndist f 0)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (crossoverConeIdentityHeatDensity_ne_top hR k 1) ENNReal.coe_ne_top
  have hg : Measurable g := ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hF₀ (A : P[k+1]) : Measurable (F A) :=
    ((measurable_crossoverConeHeatTransitionDensity_left k R A.val).comp
      (measurable_crossoverConeBridgePrefixEndpoint k)).mul hg
  have hF₁ (p : Q[k+1]) : Continuous (fun A : P[k+1] ↦ F A p) := by
    let e (A : P[k+1]) : P[k+1] × P[k+1] := (L p,A)
    have he : Continuous e := continuous_const.prodMk continuous_id
    let K (x : P[k+1] × P[k+1]) := crossoverConeHeatTransitionDensity k R x.1 x.2.val
    have hK : Continuous K := continuous_crossoverConeHeatTransitionDensity_joint k R
    change Continuous ((fun a : ℝ≥0∞ ↦ a*g p) ∘ (K ∘ e))
    exact (ENNReal.continuous_mul_const (a := g p) ENNReal.coe_ne_top).comp (hK.comp he)
  have hBase : FirstCountableTopology M[k+1] := by
    change FirstCountableTopology (Fin (k+1) → Fin (k+1) → ℂ)
    infer_instance
  have hInd : Topology.IsInducing (Subtype.val : P[k+1] → M[k+1]) := .subtypeVal
  have hFirst : FirstCountableTopology P[k+1] := hInd.firstCountableTopology
  have hNum : Continuous (fun A : P[k+1] ↦ ∫⁻ p, F A p ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro A
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ B)
    · exact Eventually.of_forall hF₀
    · refine Eventually.of_forall fun A' ↦ Eventually.of_forall fun p ↦ ?_
      exact mul_le_mul' (crossoverConeHeatTransitionDensity_le_return hR k (L p) A'.val)
        (ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f p))
    · simpa using hB
    · exact Eventually.of_forall fun p ↦ (hF₁ p).tendsto A
  change Continuous (fun A : P[k+1] ↦ (∫⁻ p, F A p ∂μ) / crossoverConeIdentityHeatDensity k T A.val)
  apply continuous_iff_continuousAt.mpr
  intro A
  exact ENNReal.Tendsto.div (hNum.tendsto A) (Or.inr (crossoverConeIdentityHeatDensity_pos hT k A.val).ne')
    ((continuous_crossoverConeIdentityHeatDensity k T).tendsto A)
    (Or.inl (crossoverConeIdentityHeatDensity_ne_top hT k A.val))

end NHBandPoisson
