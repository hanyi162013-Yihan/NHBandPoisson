module

public import NHBandPoisson.CrossoverConeBridgePairWindow

/-! The actual pinned bridge law at two interior times is the free
pair law tilted by the last heat transition to the identity. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Q[" k "]" => C(unitInterval,M[k])
local notation "Y[" k "]" => M[k] × M[k]
local notation "Z[" k "]" => P[k] × P[k]

private theorem measurable_crossoverConePairBoundedContinuous (k : ℕ)
    (f : Y[k+1] →ᵇ NNReal) : Measurable (fun p ↦ (f p : ℝ≥0∞)) := by
  let g : ((Fin (k+1) → Fin (k+1) → ℂ) × (Fin (k+1) → Fin (k+1) → ℂ)) →ᵇ NNReal := f
  change Measurable (fun p ↦ (g p : ℝ≥0∞))
  exact ENNReal.continuous_coe.measurable.comp g.continuous.measurable

set_option maxHeartbeats 1800000 in
theorem continuousOn_crossoverConeBridgePairObservable {U T : ℝ} (hU : 0<U) (hT : 0<T)
    (k : ℕ) (S R : ℝ) (f : Y[k+1] →ᵇ NNReal) :
    ContinuousOn (crossoverConeBridgePairObservable k S R U T (fun p ↦ (f p : ℝ≥0∞)))
      {Q | Q.PosDef} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let μ := crossoverConeFreePairMeasure k S R
  let g (p : Y[k+1]) : ℝ≥0∞ := f p
  let F (A : P[k+1]) (p : Z[k+1]) := crossoverConeHeatTransitionDensity k U p.2 A.val * g (p.1.val,p.2.val)
  let B : ℝ≥0∞ := crossoverConeIdentityHeatDensity k U 1 * ↑(nndist f 0)
  have hg : Measurable g := measurable_crossoverConePairBoundedContinuous k f
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (crossoverConeIdentityHeatDensity_ne_top hU k 1) ENNReal.coe_ne_top
  have hF₀ (A : P[k+1]) : Measurable (F A) := by
    let e (p : Z[k+1]) := (p,A.val)
    have he : Measurable e := measurable_id.prodMk measurable_const
    let K (p : Z[k+1] × M[k+1]) := crossoverConeHeatTransitionDensity k U p.1.2 p.2 * g (p.1.1.val,p.1.2.val)
    have hK : Measurable K := measurable_crossoverConeBridgePairIntegrand k U g hg
    change Measurable (K ∘ e)
    exact hK.comp he
  have hF₁ (p : Z[k+1]) : Continuous (fun A : P[k+1] ↦ F A p) := by
    let e (A : P[k+1]) := (p.2,A)
    have he : Continuous e := continuous_const.prodMk continuous_id
    let K (q : Z[k+1]) := crossoverConeHeatTransitionDensity k U q.1 q.2.val
    have hK : Continuous K := continuous_crossoverConeHeatTransitionDensity_joint k U
    let c : ℝ≥0∞ := g (p.1.val,p.2.val)
    change Continuous ((fun a : ℝ≥0∞ ↦ a*c) ∘ (K ∘ e))
    exact (ENNReal.continuous_mul_const (a := c) (show c ≠ ⊤ from ENNReal.coe_ne_top)).comp (hK.comp he)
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
      exact mul_le_mul' (crossoverConeHeatTransitionDensity_le_return hU k p.2 A'.val)
        (ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f _))
    · simpa using hB
    · exact Eventually.of_forall fun p ↦ (hF₁ p).tendsto A
  change Continuous (fun A : P[k+1] ↦ (∫⁻ p, F A p ∂μ) / crossoverConeIdentityHeatDensity k T A.val)
  apply continuous_iff_continuousAt.mpr
  intro A
  exact ENNReal.Tendsto.div (hNum.tendsto A) (Or.inr (crossoverConeIdentityHeatDensity_pos hT k A.val).ne')
    ((continuous_crossoverConeIdentityHeatDensity k T).tendsto A)
    (Or.inl (crossoverConeIdentityHeatDensity_ne_top hT k A.val))

set_option maxHeartbeats 2400000 in
theorem lintegral_crossoverPinnedWeylConeBridgeLaw_pair_at_times_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw : w<1) (f : Y[k+1] →ᵇ NNReal) :
    let S := T*((u:ℝ)-0)
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    (∫⁻ p : Q[k+1], f (p u,p w) ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])) =
      crossoverConeBridgePairObservable k S R U T (fun q ↦ (f q : ℝ≥0∞)) 1 := by
  intro S R U
  let hU : 0<U := mul_pos hT (sub_pos.mpr hw)
  let G (q : Y[k+1]) := (f q : ℝ≥0∞)
  let F := crossoverConeBridgePairObservable k S R U T G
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
  let e : C(Q[k+1],Y[k+1]) := ⟨fun p ↦ (p u,p w),(continuous_eval_const u).prodMk (continuous_eval_const w)⟩
  have hTest := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hL) (f.compContinuous e)
  have hρ : ∀ᵐ Q ∂(ρ:Measure M[k+1]), Q ∈ {Q : M[k+1] | Q.PosDef} :=
    (ae_crossoverFreeWeylConeTerminalLaw_posDef_strictLogSpectrum hT k).mono fun _ h ↦ h.1
  have hF : ContinuousWithinAt F {Q : M[k+1] | Q.PosDef} 1 :=
    (continuousOn_crossoverConeBridgePairObservable hU hT k S R f) 1 Matrix.PosDef.one
  have hLim := tendsto_lintegral_cond_ball_of_continuousWithinAt ρ 1 _ hρ F hF r hr hW hPos
  have hEq (n : ℕ) : (∫⁻ p : Q[k+1], f (p u,p w) ∂(L n:Measure Q[k+1])) =
      ∫⁻ Q, F Q ∂(M n:Measure M[k+1]) := by
    change (∫⁻ p : Q[k+1], G (p u,p w) ∂cond (A:Measure Q[k+1]) (E n)) =
      ∫⁻ Q, F Q ∂cond (ρ:Measure M[k+1]) (W n)
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,lintegral_smul_measure,lintegral_smul_measure,hMass]
    congr 1
    exact lintegral_crossoverFreeWeylConePathLaw_pair_terminalWindow_heat hT k u w hu₀ huw hw G
      (measurable_crossoverConePairBoundedContinuous k f) (W n) (hW n)
  exact tendsto_nhds_unique hTest (hLim.congr fun n ↦ (hEq n).symm)

theorem map_crossoverPinnedWeylConeBridgeLaw_pair_at_times_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw : w<1) :
    let S := T*((u:ℝ)-0)
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦ (p u,p w)) =
      ((crossoverConeFreePairMeasure k S R).withDensity
        (fun p ↦ crossoverConeHeatTransitionDensity k U p.2 1 /
          crossoverConeIdentityHeatDensity k T 1)).map
        (Prod.map Subtype.val Subtype.val) := by
  intro S R U
  let μ := crossoverConeFreePairMeasure k S R
  let d := crossoverConeIdentityHeatDensity k T 1
  let K (p : Z[k+1]) := crossoverConeHeatTransitionDensity k U p.2 1
  let v (p : Z[k+1]) := K p/d
  let e (p : Q[k+1]) := (p u,p w)
  let j : Z[k+1] → Y[k+1] := Prod.map Subtype.val Subtype.val
  have hK : Measurable K := (measurable_crossoverConeHeatTransitionDensity_left k U 1).comp measurable_snd
  have hv : Measurable v := hK.div measurable_const
  have he : Measurable e := (continuous_eval_const u).measurable.prodMk (continuous_eval_const w).measurable
  have hj : Measurable j := measurable_subtype_coe.prodMap measurable_subtype_coe
  have hTopo : TopologicalSpace.PseudoMetrizableSpace Y[k+1] := by
    change TopologicalSpace.PseudoMetrizableSpace
      ((Fin (k+1) → Fin (k+1) → ℂ) × (Fin (k+1) → Fin (k+1) → ℂ))
    infer_instance
  have hBorel : BorelSpace Y[k+1] := by
    change BorelSpace ((Fin (k+1) → Fin (k+1) → ℂ) × (Fin (k+1) → Fin (k+1) → ℂ))
    infer_instance
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  let F (q : Y[k+1]) := (f q : ℝ≥0∞)
  let H := F ∘ j
  have hF : Measurable F := measurable_crossoverConePairBoundedContinuous k f
  have hH : Measurable H := hF.comp hj
  change (∫⁻ q, F q ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map e) =
    ∫⁻ q, F q ∂(μ.withDensity v).map j
  rw [lintegral_map hF he,lintegral_map hF hj]
  change (∫⁻ p : Q[k+1], f (p u,p w) ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])) =
    ∫⁻ p, H p ∂μ.withDensity v
  rw [lintegral_withDensity_eq_lintegral_mul _ hv hH,
    lintegral_crossoverPinnedWeylConeBridgeLaw_pair_at_times_heat hT k u w hu₀ huw hw f]
  let L (p : Z[k+1]) := K p * H p
  have hL : Measurable L := hK.mul hH
  change (∫⁻ p, L p ∂μ)/d = ∫⁻ p, v p * H p ∂μ
  rw [ENNReal.div_eq_inv_mul,← lintegral_const_mul d⁻¹ hL]
  apply lintegral_congr
  intro p
  unfold v L
  rw [ENNReal.div_eq_inv_mul,mul_assoc]

end NHBandPoisson
