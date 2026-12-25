module

public import NHBandPoisson.CrossoverConeBridgePrefixLaw
public import NHBandPoisson.NormalizedDensityTotalVariationLimit

/-! Conditioning the free cone loop on shrinking terminal balls
converges in total variation on every strictly interior path prefix. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Q[" k "]" => C(unitInterval,M[k])

def crossoverConeConditionedPrefixDensity (k : ℕ) (R T : ℝ) (ρ : Measure M[k+1])
    (p : Q[k+1]) : ℝ≥0∞ :=
  ∫⁻ A, crossoverConeHeatTransitionDensity k R (crossoverPositiveConeLift (p 1)) A /
    crossoverConeIdentityHeatDensity k T A ∂ρ

private theorem measurable_crossoverConeConditionedPrefixWeight (k : ℕ) (R T : ℝ) :
    Measurable (fun q : Q[k+1] × M[k+1] ↦
      crossoverConeHeatTransitionDensity k R (crossoverPositiveConeLift (q.1 1)) q.2 /
        crossoverConeIdentityHeatDensity k T q.2) := by
  let L (p : Q[k+1]) := crossoverPositiveConeLift (p 1)
  have hL : Measurable L := (measurable_crossoverPositiveConeLift (k+1)).comp
    (continuous_eval_const (1:unitInterval)).measurable
  exact ((measurable_crossoverConeHeatTransitionDensity_joint k R).comp
    (hL.prodMap measurable_id)).div
      ((measurable_crossoverConeIdentityHeatDensity k T).comp measurable_snd)

theorem measurable_crossoverConeConditionedPrefixDensity (k : ℕ) (R T : ℝ)
    (ρ : Measure M[k+1]) [SFinite ρ] :
    Measurable (crossoverConeConditionedPrefixDensity k R T ρ) :=
  (measurable_crossoverConeConditionedPrefixWeight k R T).lintegral_prod_right'

set_option maxHeartbeats 4300000 in
theorem map_crossoverFreeWeylConePathLaw_condition_prefix_eq_withDensity
    {T : ℝ} (hT : 0<T) (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1)
    (W : Set M[k+1]) (hW : MeasurableSet W)
    (hρ : (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]) W ≠ 0)
    (hE : (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])
      ((fun p : Q[k+1] ↦ p 1) ⁻¹' W) ≠ 0) :
    let R := T*(1-(u:ℝ))
    let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    let ρ := crossoverConditionalProbability (crossoverFreeWeylConeTerminalLaw hT k) W hρ
    let μ := crossoverConditionalProbability (crossoverFreeWeylConePathLaw hT k)
      ((fun p : Q[k+1] ↦ p 1) ⁻¹' W) hE
    (μ : Measure Q[k+1]).map (crossoverConeAffinePrefix (k+1) u) =
      (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1]).withDensity
        (crossoverConeConditionedPrefixDensity k R T (ρ : Measure M[k+1])) := by
  intro R hS ρ μ
  let E := (fun p : Q[k+1] ↦ p 1) ⁻¹' W
  let σ := (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1])
  let ρ₀ := crossoverFreeWeylConeTerminalLaw hT k
  let μ₀ := crossoverFreeWeylConePathLaw hT k
  let e := crossoverConeAffinePrefix (k+1) u
  let L (p : Q[k+1]) := crossoverPositiveConeLift (p 1)
  let H (p : Q[k+1]) (A : M[k+1]) := crossoverConeHeatTransitionDensity k R (L p) A
  let D := crossoverConeIdentityHeatDensity k T
  let G (q : Q[k+1] × M[k+1]) := H q.1 q.2 / D q.2
  let g := crossoverConeConditionedPrefixDensity k R T (ρ : Measure M[k+1])
  have hL : Measurable L := (measurable_crossoverPositiveConeLift (k+1)).comp
    (continuous_eval_const (1:unitInterval)).measurable
  have hG : Measurable G := measurable_crossoverConeConditionedPrefixWeight k R T
  have hg : Measurable g := measurable_crossoverConeConditionedPrefixDensity k R T _
  have he : Measurable e := (continuous_crossoverConeAffinePrefix (k+1) u).measurable
  have hMass : (ρ₀ : Measure M[k+1]) W = (μ₀ : Measure Q[k+1]) E := by
    unfold ρ₀ crossoverFreeWeylConeTerminalLaw
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply
      (continuous_eval_const (1:unitInterval)).measurable hW]
  change (μ : Measure Q[k+1]).map e = σ.withDensity g
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf he,lintegral_withDensity_eq_lintegral_mul _ hg hf]
  change (∫⁻ p, f (e p) ∂(μ:Measure Q[k+1])) = ∫⁻ p, g p*f p ∂σ
  have hBefore : (∫⁻ p, f (e p) ∂(μ:Measure Q[k+1])) =
      ∫⁻ A, crossoverConeBridgePrefixObservable k hS R T f A ∂(ρ:Measure M[k+1]) := by
    change (∫⁻ p, f (e p) ∂cond (μ₀ : Measure Q[k+1]) E) =
      ∫⁻ A, crossoverConeBridgePrefixObservable k hS R T f A ∂cond (ρ₀ : Measure M[k+1]) W
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,lintegral_smul_measure,lintegral_smul_measure,hMass]
    congr 1
    exact lintegral_crossoverFreeWeylConePathLaw_prefix_terminalWindow_heat hT k u hu₀ hu₁ f hf W hW
  rw [hBefore]
  calc
    _ = ∫⁻ A, ∫⁻ p, G (p,A)*f p ∂σ ∂(ρ:Measure M[k+1]) := by
      apply lintegral_congr
      intro A
      let a (p : Q[k+1]) := H p A * f p
      have ha : Measurable a := ((measurable_crossoverConeHeatTransitionDensity_left k R A).comp hL).mul hf
      change (∫⁻ p, a p ∂σ)/D A = _
      rw [ENNReal.div_eq_inv_mul,← lintegral_const_mul (D A)⁻¹ ha]
      apply lintegral_congr
      intro p
      change (D A)⁻¹*(H p A*f p)=(H p A/D A)*f p
      rw [ENNReal.div_eq_inv_mul,mul_assoc]
    _ = ∫⁻ p, ∫⁻ A, G (p,A)*f p ∂(ρ:Measure M[k+1]) ∂σ :=
      (lintegral_lintegral_swap (f := fun p A ↦ G (p,A)*f p)
        (hG.mul (hf.comp measurable_fst)).aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro p
      have hGp : Measurable (fun A ↦ G (p,A)) := hG.comp (measurable_const.prodMk measurable_id)
      exact lintegral_mul_const _ hGp

set_option maxHeartbeats 1800000 in
theorem continuousWithinAt_crossoverConeConditionedPrefixWeight_one {R T : ℝ}
    (hT : 0<T) (k : ℕ) (P : P[k+1]) :
    ContinuousWithinAt (fun A ↦ crossoverConeHeatTransitionDensity k R P A /
      crossoverConeIdentityHeatDensity k T A) {A | A.PosDef} 1 := by
  let g (A : M[k+1]) := crossoverConeHeatTransitionDensity k R P A /
    crossoverConeIdentityHeatDensity k T A
  let G (A : P[k+1]) := crossoverConeHeatTransitionDensity k R P A.val
  let D (A : P[k+1]) := crossoverConeIdentityHeatDensity k T A.val
  let e (A : P[k+1]) : P[k+1] × P[k+1] := (P,A)
  let H (p : P[k+1] × P[k+1]) := crossoverConeHeatTransitionDensity k R p.1 p.2.val
  have hH : Continuous H := continuous_crossoverConeHeatTransitionDensity_joint k R
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hG : Continuous G := by
    change Continuous (H ∘ e)
    exact hH.comp he
  have hD : Continuous D := continuous_crossoverConeIdentityHeatDensity k T
  have hGD : Continuous (fun A : P[k+1] ↦ G A / D A) := by
    apply continuous_iff_continuousAt.mpr
    intro A
    exact ENNReal.Tendsto.div (hG.tendsto A)
      (Or.inr (crossoverConeIdentityHeatDensity_pos hT k A.val).ne') (hD.tendsto A)
      (Or.inl (crossoverConeIdentityHeatDensity_ne_top hT k A.val))
  have hOn : ContinuousOn g {A | A.PosDef} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hGD
  exact hOn 1 Matrix.PosDef.one

set_option maxHeartbeats 3000000 in
theorem tendsto_tvDist_crossoverFreeWeylConePathLaw_condition_returnBall_prefix
    {T : ℝ} (hT : 0<T) (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ n, 0<r n) :
    let hE (n : ℕ) := measure_crossoverFreeWeylConePathLaw_returnBallEvent_ne_zero hT k (hr₀ n)
    let e := crossoverConeAffinePrefix (k+1) u
    Tendsto (fun n ↦ tvDist
      ((crossoverConditionalProbability (crossoverFreeWeylConePathLaw hT k)
        (crossoverConeReturnBallEvent k (r n)) (hE n) : Measure Q[k+1]).map e)
      ((crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map e)) atTop (𝓝 0) := by
  intro hE e
  let R := T*(1-(u:ℝ))
  let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
  let μ := (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1])
  let ν := crossoverFreeWeylConeTerminalLaw hT k
  let W (n : ℕ) := Metric.ball (1:M[k+1]) (r n)
  have hW (n : ℕ) : MeasurableSet (W n) := by
    change MeasurableSet (@Metric.ball (Fin (k+1) → Fin (k+1) → ℂ) _ (1:M[k+1]) (r n))
    exact Metric.isOpen_ball.measurableSet
  have hρ (n : ℕ) : (ν : Measure M[k+1]) (W n) ≠ 0 := by
    unfold ν crossoverFreeWeylConeTerminalLaw
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply
      (continuous_eval_const (1:unitInterval)).measurable (hW n)]
    exact hE n
  let ρ (n : ℕ) := crossoverConditionalProbability ν (W n) (hρ n)
  let μₙ (n : ℕ) := (crossoverConditionalProbability (crossoverFreeWeylConePathLaw hT k)
    (crossoverConeReturnBallEvent k (r n)) (hE n) : Measure Q[k+1]).map e
  let μ₀ := (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map e
  let F (n : ℕ) := crossoverConeConditionedPrefixDensity k R T (ρ n : Measure M[k+1])
  let f (p : Q[k+1]) := crossoverConeHeatTransitionDensity k R (crossoverPositiveConeLift (p 1)) 1 /
    crossoverConeIdentityHeatDensity k T 1
  have he : Measurable e := (continuous_crossoverConeAffinePrefix (k+1) u).measurable
  have hF (n : ℕ) : Measurable (F n) := measurable_crossoverConeConditionedPrefixDensity k R T _
  have hf : Measurable f := (((measurable_crossoverConeHeatTransitionDensity_left k R 1).comp
    (measurable_crossoverPositiveConeLift (k+1))).comp
      (continuous_eval_const (1:unitInterval)).measurable).div measurable_const
  have hμ (n : ℕ) : μₙ n = μ.withDensity (F n) :=
    map_crossoverFreeWeylConePathLaw_condition_prefix_eq_withDensity hT k u hu₀ hu₁ (W n) (hW n) (hρ n) (hE n)
  have hμ₀ : μ₀ = μ.withDensity f := map_crossoverPinnedWeylConeBridgeLaw_prefix_heat hT k u hu₀ hu₁
  have hFM (n : ℕ) : (∫⁻ p, F n p ∂μ)=1 := by
    have hProb : IsProbabilityMeasure (μₙ n) :=
      (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
    have h := hProb.measure_univ
    rw [hμ n,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    exact h
  have hfM : (∫⁻ p, f p ∂μ)=1 := by
    have hProb : IsProbabilityMeasure μ₀ :=
      (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
    have h := hProb.measure_univ
    rw [hμ₀,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    exact h
  have hν : ∀ᵐ A ∂(ν:Measure M[k+1]), A ∈ {A | A.PosDef} :=
    (ae_crossoverFreeWeylConeTerminalLaw_posDef_strictLogSpectrum hT k).mono fun _ h ↦ h.1
  have hPoint (p : Q[k+1]) : Tendsto (fun n ↦ F n p) atTop (𝓝 (f p)) :=
    tendsto_lintegral_cond_ball_of_continuousWithinAt ν 1 _ hν _
      (continuousWithinAt_crossoverConeConditionedPrefixWeight_one hT k (crossoverPositiveConeLift (p 1)))
      r hr hW hρ
  have h := tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one μ F f hF hf hFM hfM
    (ae_of_all _ hPoint)
  change Tendsto (fun n ↦ tvDist (μₙ n) μ₀) atTop (𝓝 0)
  exact h.congr (fun n ↦ by rw [hμ n,hμ₀])

end NHBandPoisson
