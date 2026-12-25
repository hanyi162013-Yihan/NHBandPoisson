module

public import NHBandPoisson.CrossoverConeBridgeHeatWindow

/-! The pinned bridge time slice is the free time slice tilted by the
remaining heat transition to the identity and divided by the return density. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Q[" k "]" => C(unitInterval,M[k])

set_option maxHeartbeats 2300000 in
theorem continuousOn_crossoverConeBridgeHeatObservable {R T : ℝ} (hR : 0<R) (hT : 0<T)
    (k : ℕ) (S : ℝ) (f : M[k+1] →ᵇ NNReal) :
    ContinuousOn (crossoverConeBridgeHeatObservable k S R T (fun Q ↦ (f Q : ℝ≥0∞)))
      {Q | Q.PosDef} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let μ := crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1]))
  let F (Q P : P[k+1]) := crossoverConeHeatTransitionDensity k R P Q.val * (f P.val:ℝ≥0∞)
  let B : ℝ≥0∞ := crossoverConeIdentityHeatDensity k R 1 * ↑(nndist f 0)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (crossoverConeIdentityHeatDensity_ne_top hR k 1) ENNReal.coe_ne_top
  have hF₀ (Q : P[k+1]) : Measurable (F Q) := by
    exact (measurable_crossoverConeHeatTransitionDensity_left k R Q.val).mul
      ((ENNReal.continuous_coe.comp f.continuous).measurable.comp measurable_subtype_coe)
  have hF₁ (P : P[k+1]) : Continuous (fun Q : P[k+1] ↦ F Q P) := by
    let e (Q : P[k+1]) : P[k+1] × P[k+1] := (P,Q)
    have he : Continuous e := continuous_const.prodMk continuous_id
    let K (p : P[k+1] × P[k+1]) := crossoverConeHeatTransitionDensity k R p.1 p.2.val
    have hK : Continuous K := continuous_crossoverConeHeatTransitionDensity_joint k R
    let c : ℝ≥0∞ := f P.val
    change Continuous ((fun a : ℝ≥0∞ ↦ a*c) ∘ (K ∘ e))
    exact (ENNReal.continuous_mul_const (a := c) (show c ≠ ⊤ from ENNReal.coe_ne_top)).comp (hK.comp he)
  have hBase : FirstCountableTopology M[k+1] := by
    change FirstCountableTopology (Fin (k+1) → Fin (k+1) → ℂ)
    infer_instance
  have hInd : Topology.IsInducing (Subtype.val : P[k+1] → M[k+1]) := .subtypeVal
  have hFirst : FirstCountableTopology P[k+1] := hInd.firstCountableTopology
  have hNum : Continuous (fun Q : P[k+1] ↦ ∫⁻ P, F Q P ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro Q
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ B)
    · exact Eventually.of_forall hF₀
    · refine Eventually.of_forall fun Q' ↦ Eventually.of_forall fun P ↦ ?_
      exact mul_le_mul' (crossoverConeHeatTransitionDensity_le_return hR k P Q'.val)
        (ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f P.val))
    · simpa using hB
    · exact Eventually.of_forall fun P ↦ (hF₁ P).tendsto Q
  change Continuous (fun Q : P[k+1] ↦ (∫⁻ P, F Q P ∂μ) / crossoverConeIdentityHeatDensity k T Q.val)
  apply continuous_iff_continuousAt.mpr
  intro Q
  exact ENNReal.Tendsto.div (hNum.tendsto Q) (Or.inr (crossoverConeIdentityHeatDensity_pos hT k Q.val).ne')
    ((continuous_crossoverConeIdentityHeatDensity k T).tendsto Q)
    (Or.inl (crossoverConeIdentityHeatDensity_ne_top hT k Q.val))

theorem tendsto_lintegral_cond_ball_of_continuousWithinAt {X : Type*}
    [MetricSpace X] [MeasurableSpace X] (ρ : ProbabilityMeasure X)
    (q : X) (D : Set X) (hD : ∀ᵐ a ∂(ρ:Measure X), a∈D)
    (F : X → ℝ≥0∞) (hF : ContinuousWithinAt F D q)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hW : ∀ n, MeasurableSet (Metric.ball q (r n)))
    (hr₀ : ∀ n, (ρ:Measure X) (Metric.ball q (r n)) ≠ 0) :
    Tendsto (fun n ↦ ∫⁻ Q, F Q ∂(crossoverConditionalProbability ρ (Metric.ball q (r n)) (hr₀ n) : Measure X))
      atTop (𝓝 (F q)) := by
  let μ (n : ℕ) := (crossoverConditionalProbability ρ (Metric.ball q (r n)) (hr₀ n) : Measure X)
  have hμ (n : ℕ) : ∀ᵐ a ∂μ n, a∈Metric.ball q (r n) ∧ a∈D := by
    change ∀ᵐ a ∂(((ρ:Measure X) (Metric.ball q (r n)))⁻¹ •
      (ρ:Measure X).restrict (Metric.ball q (r n))), _
    apply Measure.ae_smul_measure
    exact (ae_restrict_mem (hW n)).and
      ((ae_mono Measure.restrict_le_self) hD)
  have hLoc {A : Set X} (hA : A ∈ 𝓝[D] q) : ∀ᶠ n in atTop, ∀ᵐ Q ∂μ n, Q∈A := by
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hA
    filter_upwards [hr.eventually_lt_const hδ] with n hn
    filter_upwards [hμ n] with a ha
    exact hsub ⟨(show dist a q < r n from ha.1).trans hn,ha.2⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    have hB : {x | b<F x} ∈ 𝓝[D] q := (tendsto_order.mp hF.tendsto).1 b hb
    filter_upwards [hLoc hB] with n hn
    refine hab.trans_le ?_
    calc
      b = ∫⁻ _ : X, b ∂μ n := by simp [μ]
      _ ≤ ∫⁻ Q, F Q ∂μ n := lintegral_mono_ae (hn.mono fun _ h ↦ h.le)
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    have hB : {x | F x<b} ∈ 𝓝[D] q := (tendsto_order.mp hF.tendsto).2 b hb
    filter_upwards [hLoc hB] with n hn
    refine lt_of_le_of_lt ?_ hba
    calc
      (∫⁻ Q, F Q ∂μ n) ≤ ∫⁻ _ : X, b ∂μ n := lintegral_mono_ae (hn.mono fun _ h ↦ h.le)
      _ = b := by simp [μ]

set_option maxHeartbeats 2600000 in
theorem lintegral_crossoverPinnedWeylConeBridgeLaw_at_time_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) (f : M[k+1] →ᵇ NNReal) :
    let S := T*((u:ℝ)-0)
    let R := T*(1-(u:ℝ))
    (∫⁻ p : Q[k+1], f (p u) ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])) =
      crossoverConeBridgeHeatObservable k S R T (fun Q ↦ (f Q : ℝ≥0∞)) 1 := by
  intro S R
  let hR : 0<R := mul_pos hT (sub_pos.mpr hu₁)
  let G (Q : M[k+1]) := (f Q : ℝ≥0∞)
  let F := crossoverConeBridgeHeatObservable k S R T G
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
  let e : C(Q[k+1],M[k+1]) := ⟨fun p ↦ p u,continuous_eval_const u⟩
  have hTest := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hL) (f.compContinuous e)
  have hρ : ∀ᵐ Q ∂(ρ:Measure M[k+1]), Q ∈ {Q : M[k+1] | Q.PosDef} :=
    (ae_crossoverFreeWeylConeTerminalLaw_posDef_strictLogSpectrum hT k).mono fun _ h ↦ h.1
  have hF : ContinuousWithinAt F {Q : M[k+1] | Q.PosDef} 1 :=
    (continuousOn_crossoverConeBridgeHeatObservable hR hT k S f) 1 Matrix.PosDef.one
  have hLim := tendsto_lintegral_cond_ball_of_continuousWithinAt ρ 1 _ hρ F hF r hr hW hPos
  have hEq (n : ℕ) : (∫⁻ p : Q[k+1], f (p u) ∂(L n:Measure Q[k+1])) =
      ∫⁻ Q, F Q ∂(M n:Measure M[k+1]) := by
    change (∫⁻ p : Q[k+1], G (p u) ∂cond (A:Measure Q[k+1]) (E n)) =
      ∫⁻ Q, F Q ∂cond (ρ:Measure M[k+1]) (W n)
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,lintegral_smul_measure,lintegral_smul_measure,hMass]
    congr 1
    exact lintegral_crossoverFreeWeylConePathLaw_terminalWindow_heat hT k u hu₀ hu₁ G
      (ENNReal.continuous_coe.measurable.comp f.continuous.measurable) (W n) (hW n)
  exact tendsto_nhds_unique hTest (hLim.congr fun n ↦ (hEq n).symm)

theorem map_crossoverPinnedWeylConeBridgeLaw_at_time_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let S := T*((u:ℝ)-0)
    let R := T*(1-(u:ℝ))
    let I := crossoverConeDiagonalState (0:V[k+1])
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦ p u) =
      ((crossoverFreeWeylConeKernel S k I).withDensity
        (fun P ↦ crossoverConeHeatTransitionDensity k R P 1 /
          crossoverConeIdentityHeatDensity k T 1)).map Subtype.val := by
  intro S R I
  have hEval : Measurable (fun p : Q[k+1] ↦ p u) := (continuous_eval_const u).measurable
  have hK := measurable_crossoverConeHeatTransitionDensity_left k R 1
  let d := crossoverConeIdentityHeatDensity k T 1
  let μ := crossoverFreeWeylConeKernel S k I
  let w (P : P[k+1]) := crossoverConeHeatTransitionDensity k R P 1/d
  have hw : Measurable w := hK.div measurable_const
  have hPseudo : TopologicalSpace.PseudoMetrizableSpace M[k+1] := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin (k+1) → Fin (k+1) → ℂ)
    infer_instance
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  let F (q : M[k+1]) := (f q : ℝ≥0∞)
  let H (P : P[k+1]) := (f P.val : ℝ≥0∞)
  have hF : Measurable F := ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hH : Measurable H := hF.comp measurable_subtype_coe
  change (∫⁻ q, F q ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦ p u)) =
    ∫⁻ q, F q ∂(μ.withDensity w).map Subtype.val
  rw [lintegral_map hF hEval,lintegral_map hF measurable_subtype_coe]
  change (∫⁻ p : Q[k+1], f (p u) ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])) =
    ∫⁻ P, H P ∂μ.withDensity w
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hH,
    lintegral_crossoverPinnedWeylConeBridgeLaw_at_time_heat hT k u hu₀ hu₁ f]
  change (∫⁻ P, crossoverConeHeatTransitionDensity k R P 1 * H P ∂μ)/d =
    ∫⁻ P, w P * H P ∂μ
  let L (P : P[k+1]) := crossoverConeHeatTransitionDensity k R P 1 * H P
  have hL : Measurable L := hK.mul hH
  change (∫⁻ P, L P ∂μ)/d = _
  rw [ENNReal.div_eq_inv_mul,← lintegral_const_mul d⁻¹ hL]
  apply lintegral_congr
  intro P
  unfold w
  rw [ENNReal.div_eq_inv_mul,mul_assoc]

end NHBandPoisson
