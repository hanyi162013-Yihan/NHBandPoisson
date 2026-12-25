module

public import NHBandPoisson.CrossoverConeBridgeTimeSlice
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! A free cone transition from the identity satisfies the heat kernel
composition formula pointwise throughout the positive cone. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Q[" k "]" => C(unitInterval,M[k])
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

theorem measure_crossoverFreeWeylConeTerminalLaw_open_pos {T : ℝ} (hT : 0<T)
    (k : ℕ) {W : Set M[k+1]} (hW : IsOpen W) (hN : ∃ Q ∈ W, Matrix.PosDef Q) :
    0 < (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]) W := by
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let H := crossoverConeEndpointChart k
  let S := H ⁻¹' W
  have hB : BorelSpace M[k+1] := by
    change BorelSpace (Fin (k+1) → Fin (k+1) → ℂ)
    infer_instance
  have hW' : MeasurableSet W := hW.measurableSet
  have hH : Continuous H := continuous_crossoverConeEndpointChart k
  have hS : IsOpen S := hW.preimage hH
  obtain ⟨Q,hQ,hP⟩ := hN
  have hQrange : Q ∈ range H := by
    change Q ∈ range (crossoverPositiveConeChartMap k)
    rw [range_crossoverPositiveConeChartMap]
    exact hP
  obtain ⟨q,hq⟩ := hQrange
  have hN : S.Nonempty := ⟨q,show H q ∈ W by rwa [hq]⟩
  unfold crossoverFreeWeylConeTerminalLaw
  rw [ProbabilityMeasure.toMeasure_map,map_crossoverFreeWeylConePathLaw_terminal_density]
  let μ := (crossoverCholeskyEndpointMarginal hT v k : Measure Y[k])
  change 0 < (μ.map H) W
  rw [Measure.map_apply hH.measurable hW']
  exact crossoverCholeskyEndpointMarginal_pos_open hT v k hS hN

private theorem crossoverConeBridgeHeatObservable_one {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) (Q : P[k+1]) :
    let S := T*((u:ℝ)-0)
    let R := T*(1-(u:ℝ))
    crossoverConeBridgeHeatObservable k S R T (fun _ ↦ 1) Q.val = 1 := by
  intro S R
  let ρ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  let F := crossoverConeBridgeHeatObservable k S R T (fun _ ↦ 1)
  let D := {Q : M[k+1] | Q.PosDef}
  let hR : 0<R := mul_pos hT (sub_pos.mpr hu₁)
  have hB : BorelSpace M[k+1] := by
    change BorelSpace (Fin (k+1) → Fin (k+1) → ℂ)
    infer_instance
  have hF : Measurable F := measurable_crossoverConeBridgeHeatObservable k S R T _ measurable_const
  have hDensity : ρ.withDensity F = ρ.withDensity 1 := by
    ext W hW
    rw [withDensity_one,withDensity_apply _ hW]
    have h := lintegral_crossoverFreeWeylConePathLaw_terminalWindow_heat hT k u hu₀ hu₁
      (fun _ ↦ 1) measurable_const W hW
    dsimp only at h
    rw [lintegral_const,one_mul,Measure.restrict_apply_univ] at h
    change (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])
      ((fun p : Q[k+1] ↦ p 1) ⁻¹' W) = ∫⁻ Q in W, F Q ∂ρ at h
    rw [← h]
    unfold ρ crossoverFreeWeylConeTerminalLaw
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (continuous_eval_const (1:unitInterval)).measurable hW]
  have hAE : F =ᵐ[ρ] (1 : M[k+1] → ℝ≥0∞) :=
    (withDensity_eq_iff_of_sigmaFinite hF.aemeasurable measurable_const.aemeasurable).mp hDensity
  have hPD : ∀ᵐ Q ∂ρ, Q ∈ D :=
    (ae_crossoverFreeWeylConeTerminalLaw_posDef_strictLogSpectrum hT k).mono fun _ h ↦ h.1
  have hc : ContinuousWithinAt F D Q.val := by
    have h := continuousOn_crossoverConeBridgeHeatObservable hR hT k S (1 : M[k+1] →ᵇ NNReal)
    simp only [BoundedContinuousFunction.coe_one,Pi.one_apply,ENNReal.coe_one] at h
    exact h Q.val Q.property
  change F Q.val = 1
  by_contra hNe
  have hV : {q | F q ≠ 1} ∈ 𝓝[D] Q.val := hc.tendsto
    (isClosed_singleton.isOpen_compl.mem_nhds (show F Q.val ∈ ({1}:Set ℝ≥0∞)ᶜ from hNe))
  obtain ⟨V,hVQ,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
  obtain ⟨W,hWV,hW,hQW⟩ := mem_nhds_iff.mp hVQ
  have hNeg : ∀ᵐ q ∂ρ, q ∉ W := by
    filter_upwards [hPD,hAE] with q hq hEq
    exact fun hMem ↦ hSub ⟨hWV hMem,hq⟩ hEq
  have hZero : ρ W = 0 := by simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hNeg
  exact (measure_crossoverFreeWeylConeTerminalLaw_open_pos hT k hW
    ⟨Q.val,hQW,Q.property⟩).ne' hZero

theorem lintegral_crossoverConeHeatTransitionDensity_identity_semigroup {S R : ℝ}
    (hS : 0<S) (hR : 0<R) (k : ℕ) (Q : P[k+1]) :
    (∫⁻ P, crossoverConeHeatTransitionDensity k R P Q.val
      ∂crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1]))) =
      crossoverConeIdentityHeatDensity k (S+R) Q.val := by
  let T := S+R
  let hT : 0<T := add_pos hS hR
  let t : ℝ := S/T
  have ht₀ : 0<t := div_pos hS hT
  have ht₁ : t<1 := (div_lt_one hT).mpr (lt_add_of_pos_right S hR)
  let u : unitInterval := ⟨t,ht₀.le,ht₁.le⟩
  have hS' : T*((u:ℝ)-0) = S := by
    change T*(S/T-0) = S
    rw [sub_zero,mul_comm,div_mul_cancel₀ _ hT.ne']
  have hR' : T*(1-(u:ℝ)) = R := by
    change T*(1-S/T) = R
    rw [mul_sub,mul_one,mul_comm T,div_mul_cancel₀ _ hT.ne']
    unfold T
    ring
  have h := crossoverConeBridgeHeatObservable_one hT k u ht₀ ht₁ Q
  dsimp only at h
  rw [hS',hR'] at h
  unfold crossoverConeBridgeHeatObservable at h
  simp only [mul_one] at h
  let d := crossoverConeIdentityHeatDensity k T Q.val
  have hd₀ : d ≠ 0 := (crossoverConeIdentityHeatDensity_pos hT k Q.val).ne'
  have hdt : d ≠ ⊤ := crossoverConeIdentityHeatDensity_ne_top hT k Q.val
  have h' := congrArg (d * ·) h
  change d * ((∫⁻ P, crossoverConeHeatTransitionDensity k R P Q.val
    ∂crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1])))/d) = d*1 at h'
  rwa [ENNReal.div_eq_inv_mul,← mul_assoc,ENNReal.mul_inv_cancel hd₀ hdt,one_mul,mul_one] at h'

end NHBandPoisson
