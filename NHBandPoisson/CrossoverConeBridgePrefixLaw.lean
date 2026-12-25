module

public import NHBandPoisson.CrossoverConeBridgePrefixWindow

/-! The entire prefix of the actual pinned cone bridge is exactly the
free rescaled prefix biased by the return heat density. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Q[" k "]" => C(unitInterval,M[k])

set_option maxHeartbeats 2800000 in
theorem lintegral_crossoverPinnedWeylConeBridgeLaw_prefix_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) (f : Q[k+1] →ᵇ NNReal) :
    let R := T*(1-(u:ℝ))
    let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    (∫⁻ p, f (crossoverConeAffinePrefix (k+1) u p) ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])) =
      crossoverConeBridgePrefixObservable k hS R T (fun p ↦ (f p : ℝ≥0∞)) 1 := by
  intro R hS
  let hR : 0<R := mul_pos hT (sub_pos.mpr hu₁)
  let G (p : Q[k+1]) := (f p : ℝ≥0∞)
  let F := crossoverConeBridgePrefixObservable k hS R T G
  let ρ := crossoverFreeWeylConeTerminalLaw hT k
  let r (n : ℕ) : ℝ := 1/(n+1)
  let hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let W (n : ℕ) := Metric.ball (1:M[k+1]) (r n)
  have hW (n : ℕ) : MeasurableSet (W n) := by
    change MeasurableSet (@Metric.ball (Fin (k+1) → Fin (k+1) → ℂ) _ (1:M[k+1]) (r n))
    exact Metric.isOpen_ball.measurableSet
  let E (n : ℕ) := crossoverConeReturnBallEvent k (r n)
  let A := crossoverFreeWeylConePathLaw hT k
  have hE (n : ℕ) : (A:Measure Q[k+1]) (E n) ≠ 0 :=
    measure_crossoverFreeWeylConePathLaw_returnBallEvent_ne_zero hT k (by unfold r; positivity)
  have hMass (n : ℕ) : (ρ:Measure M[k+1]) (W n) = (A:Measure Q[k+1]) (E n) := by
    unfold ρ crossoverFreeWeylConeTerminalLaw
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply
      (continuous_eval_const (1:unitInterval)).measurable (hW n)]
    rfl
  have hPos (n : ℕ) : (ρ:Measure M[k+1]) (W n) ≠ 0 := by rw [hMass]; exact hE n
  let L (n : ℕ) := crossoverConditionalProbability A (E n) (hE n)
  let M (n : ℕ) := crossoverConditionalProbability ρ (W n) (hPos n)
  have hL : Tendsto L atTop (𝓝 (crossoverPinnedWeylConeBridgeLaw hT k)) :=
    tendsto_crossoverFreeWeylConePathLaw_condition_returnBall hT k r hr (by intro n; unfold r; positivity)
  let e : C(Q[k+1],Q[k+1]) :=
    ⟨crossoverConeAffinePrefix (k+1) u,continuous_crossoverConeAffinePrefix (k+1) u⟩
  have hTest := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hL) (f.compContinuous e)
  have hρ : ∀ᵐ Q ∂(ρ:Measure M[k+1]), Q ∈ {Q : M[k+1] | Q.PosDef} :=
    (ae_crossoverFreeWeylConeTerminalLaw_posDef_strictLogSpectrum hT k).mono fun _ h ↦ h.1
  have hF : ContinuousWithinAt F {Q : M[k+1] | Q.PosDef} 1 :=
    (continuousOn_crossoverConeBridgePrefixObservable hS hR hT k f) 1 Matrix.PosDef.one
  have hLim := tendsto_lintegral_cond_ball_of_continuousWithinAt ρ 1 _ hρ F hF r hr hW hPos
  have hEq (n : ℕ) : (∫⁻ p, f (crossoverConeAffinePrefix (k+1) u p) ∂(L n:Measure Q[k+1])) =
      ∫⁻ Q, F Q ∂(M n:Measure M[k+1]) := by
    change (∫⁻ p, G (crossoverConeAffinePrefix (k+1) u p) ∂cond (A:Measure Q[k+1]) (E n)) =
      ∫⁻ Q, F Q ∂cond (ρ:Measure M[k+1]) (W n)
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,lintegral_smul_measure,lintegral_smul_measure,hMass]
    congr 1
    exact lintegral_crossoverFreeWeylConePathLaw_prefix_terminalWindow_heat hT k u hu₀ hu₁ G
      (ENNReal.continuous_coe.measurable.comp f.continuous.measurable) (W n) (hW n)
  exact tendsto_nhds_unique hTest (hLim.congr fun n ↦ (hEq n).symm)

set_option maxHeartbeats 2300000 in
theorem map_crossoverPinnedWeylConeBridgeLaw_prefix_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let R := T*(1-(u:ℝ))
    let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (crossoverConeAffinePrefix (k+1) u) =
      (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1]).withDensity (fun p ↦
        crossoverConeHeatTransitionDensity k R (crossoverPositiveConeLift (p 1)) 1 /
          crossoverConeIdentityHeatDensity k T 1) := by
  intro R hS
  let μ := (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1])
  let d := crossoverConeIdentityHeatDensity k T 1
  let L (p : Q[k+1]) := crossoverPositiveConeLift (p 1)
  let K (p : Q[k+1]) := crossoverConeHeatTransitionDensity k R (L p) 1
  let v (p : Q[k+1]) := K p/d
  let e := crossoverConeAffinePrefix (k+1) u
  have hL : Measurable L := (measurable_crossoverPositiveConeLift (k+1)).comp
    (continuous_eval_const (1:unitInterval)).measurable
  have hK : Measurable K := (measurable_crossoverConeHeatTransitionDensity_left k R 1).comp hL
  have hv : Measurable v := hK.div measurable_const
  have he : Measurable e := (continuous_crossoverConeAffinePrefix (k+1) u).measurable
  have hTopo : TopologicalSpace.PseudoMetrizableSpace Q[k+1] := by
    change TopologicalSpace.PseudoMetrizableSpace C(unitInterval,Fin (k+1) → Fin (k+1) → ℂ)
    infer_instance
  have hBorel : BorelSpace Q[k+1] := by
    change BorelSpace C(unitInterval,Fin (k+1) → Fin (k+1) → ℂ)
    infer_instance
  change (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map e = μ.withDensity v
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  let G (p : Q[k+1]) := (f p : ℝ≥0∞)
  have hG : Measurable G := ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  change (∫⁻ p, G p ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map e) =
    ∫⁻ p, G p ∂μ.withDensity v
  rw [lintegral_map hG he,lintegral_withDensity_eq_lintegral_mul _ hv hG]
  change (∫⁻ p, f (crossoverConeAffinePrefix (k+1) u p) ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])) =
    ∫⁻ p, v p * G p ∂μ
  rw [lintegral_crossoverPinnedWeylConeBridgeLaw_prefix_heat hT k u hu₀ hu₁ f]
  let H (p : Q[k+1]) := K p * G p
  have hH : Measurable H := hK.mul hG
  change (∫⁻ p, H p ∂μ)/d = ∫⁻ p, v p * G p ∂μ
  rw [ENNReal.div_eq_inv_mul,← lintegral_const_mul d⁻¹ hH]
  apply lintegral_congr
  intro p
  unfold v H
  rw [ENNReal.div_eq_inv_mul,mul_assoc]

theorem absolutelyContinuous_crossoverPinnedWeylConeBridgeLaw_prefix {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (crossoverConeAffinePrefix (k+1) u) ≪
      (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1]) := by
  intro hS
  rw [map_crossoverPinnedWeylConeBridgeLaw_prefix_heat hT k u hu₀ hu₁]
  exact withDensity_absolutelyContinuous _ _

theorem absolutelyContinuous_crossoverFreeWeylConePathLaw_bridge_prefix {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1]) ≪
      (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (crossoverConeAffinePrefix (k+1) u) := by
  intro hS
  let R := T*(1-(u:ℝ))
  let hR : 0<R := mul_pos hT (sub_pos.mpr hu₁)
  let d := crossoverConeIdentityHeatDensity k T 1
  let L (p : Q[k+1]) := crossoverPositiveConeLift (p 1)
  let v (p : Q[k+1]) := crossoverConeHeatTransitionDensity k R (L p) 1 / d
  have hL : Measurable L := (measurable_crossoverPositiveConeLift (k+1)).comp
    (continuous_eval_const (1:unitInterval)).measurable
  have hv : Measurable v :=
    ((measurable_crossoverConeHeatTransitionDensity_left k R 1).comp hL).div measurable_const
  rw [map_crossoverPinnedWeylConeBridgeLaw_prefix_heat hT k u hu₀ hu₁]
  apply withDensity_absolutelyContinuous' hv.aemeasurable
  refine ae_of_all _ fun p ↦ ?_
  unfold v
  rw [ENNReal.div_eq_inv_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (crossoverConeIdentityHeatDensity_ne_top hT k 1))
    (crossoverConeIdentityHeatDensity_pos hR k _).ne'

end NHBandPoisson
