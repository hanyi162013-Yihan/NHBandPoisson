module

public import NHBandPoisson.RingLogMassRangeLimit
public import NHBandPoisson.QuadraticRingBrownianBridgeScaling
public import NHBandPoisson.SwitchExtremePairScaling
public import NHBandPoisson.PoissonSwitchBridgeKuiperLaw

/-! An explicit continuous limiting tail for the scaled log-mass range. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

def quadraticRingBridgeRangeLaw (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    ProbabilityMeasure ℝ :=
  (quadraticRingBrownianBridgePathLaw q hq hq').map unitIntervalPathRange

theorem quadraticRingBridgeRangeLaw_eq_scaled_switchRange {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    quadraticRingBridgeRangeLaw q hq hq' =
      poissonSwitchBrownianBridgeRangeLaw.map (fun x ↦ quadraticRingBridgeScale q*x) := by
  let c := quadraticRingBridgeScale q
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let A (p : ℝ × ℝ) := p.1+p.2
  have hS : Measurable (fun f : C(unitInterval, ℝ) ↦ c • f) :=
    (continuous_id.const_smul c).measurable
  have hA : Measurable A := measurable_fst.add measurable_snd
  have hM : Measurable (fun x : ℝ ↦ c*x) := measurable_const.mul measurable_id
  unfold quadraticRingBridgeRangeLaw
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge hq hq']
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map (fun f ↦ c • f)).map unitIntervalPathRange =
    ((μ.map unitIntervalExtremePair).map A).map (fun x ↦ c*x)
  rw [Measure.map_map continuous_unitIntervalPathRange.measurable hS,
    Measure.map_map hA continuous_unitIntervalExtremePair.measurable,
    Measure.map_map hM (hA.comp continuous_unitIntervalExtremePair.measurable)]
  congr 1
  funext f
  change A (unitIntervalExtremePair (c • f)) = c*A (unitIntervalExtremePair f)
  rw [unitIntervalExtremePair_smul_of_nonneg (quadraticRingBridgeScale_pos hq').le]
  change c*(unitIntervalExtremePair f).1+c*(unitIntervalExtremePair f).2 =
    c*((unitIntervalExtremePair f).1+(unitIntervalExtremePair f).2)
  ring

theorem measureReal_quadraticRingBridgeRangeLaw_Ioi {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (x : ℝ) :
    (quadraticRingBridgeRangeLaw q hq hq' : Measure ℝ).real (Ioi x) =
      poissonSwitchBridgeKuiperTail (x/quadraticRingBridgeScale q) := by
  rw [quadraticRingBridgeRangeLaw_eq_scaled_switchRange hq hq']
  let c := quadraticRingBridgeScale q
  let G := (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)
  have hM : Measurable (fun t : ℝ ↦ c*t) := measurable_const.mul measurable_id
  change (G.map (fun t ↦ c*t)).real (Ioi x) = _
  rw [measureReal_def,Measure.map_apply hM measurableSet_Ioi]
  have hSet : (fun t ↦ c*t) ⁻¹' Ioi x = Ioi (x/c) := by
    ext t
    change x < c*t ↔ x/c < t
    rw [mul_comm c t,div_lt_iff₀ (quadraticRingBridgeScale_pos hq')]
  rw [hSet,← measureReal_def,measureReal_poissonSwitchBrownianBridgeRangeLaw_Ioi]

theorem measure_quadraticRingBridgeRangeLaw_singleton {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (x : ℝ) :
    (quadraticRingBridgeRangeLaw q hq hq' : Measure ℝ) {x} = 0 := by
  rw [quadraticRingBridgeRangeLaw_eq_scaled_switchRange hq hq']
  let c := quadraticRingBridgeScale q
  let G := (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)
  have hM : Measurable (fun t : ℝ ↦ c*t) := measurable_const.mul measurable_id
  change G.map (fun t ↦ c*t) {x} = 0
  rw [Measure.map_apply hM (measurableSet_singleton _)]
  have hSet : (fun t ↦ c*t) ⁻¹' {x} = {x/c} := by
    ext t
    change c*t = x ↔ t = x/c
    rw [mul_comm c t,eq_div_iff (quadraticRingBridgeScale_pos hq').ne']
  rw [hSet,measure_poissonSwitchBrownianBridgeRangeLaw_singleton]

theorem quadraticRingBridgeRangeTail_series {q x : ℝ} (hq : q < 1) (hx : 0 < x) :
    let a := 2*(1-q)/3
    poissonSwitchBridgeKuiperTail (x/quadraticRingBridgeScale q) =
      2*(∑' n : ℕ, (4*a*(((n+1:ℕ):ℝ)*x)^2-1)*
        Real.exp (-2*a*(((n+1:ℕ):ℝ)*x)^2)) := by
  intro a
  let c := quadraticRingBridgeScale q
  have hc : 0 < c := quadraticRingBridgeScale_pos hq
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq]
  have hC : c^2 = 1/(a*poissonSwitchVarianceRate) := by
    unfold c quadraticRingBridgeScale
    exact Real.sq_sqrt (by positivity [poissonSwitchVarianceRate_pos])
  have hSquare (t : ℝ) : (t/c)^2/poissonSwitchVarianceRate = a*t^2 := by
    rw [div_pow,hC]
    field_simp [ha.ne',poissonSwitchVarianceRate_pos.ne']
  change poissonSwitchBridgeKuiperTail (x/c) = _
  rw [poissonSwitchBridgeKuiperTail,ite_eq_left (div_pos hx hc)]
  congr 1
  apply tsum_congr
  intro n
  unfold switchBridgeGaussianKernel
  rw [← mul_div_assoc,show ∀ t : ℝ,
    4*t^2/poissonSwitchVarianceRate = 4*(t^2/poissonSwitchVarianceRate) by
    intro t; ring,
    show ∀ t : ℝ,
      -(2*t^2)/poissonSwitchVarianceRate = -2*(t^2/poissonSwitchVarianceRate) by
      intro t; ring,hSquare]
  ring_nf

theorem tendsto_measureReal_quadraticRingBridgeRangeLaw_tail {ι : Type*} {l : Filter ι}
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {P : ι → ProbabilityMeasure ℝ}
    (h : Tendsto P l (𝓝 (quadraticRingBridgeRangeLaw q hq hq'))) (x : ℝ) :
    Tendsto (fun n ↦ (P n : Measure ℝ).real (Ioi x)) l
      (𝓝 (poissonSwitchBridgeKuiperTail (x/quadraticRingBridgeScale q))) := by
  have hFrontier : (quadraticRingBridgeRangeLaw q hq hq' : Measure ℝ) (frontier (Ioi x)) = 0 := by
    rw [frontier_Ioi,measure_quadraticRingBridgeRangeLaw_singleton]
  rw [← measureReal_quadraticRingBridgeRangeLaw_Ioi hq hq']
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hFrontier)

theorem tendsto_positiveRingReferenceLogMassRangeTail_of_logWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hScale : Tendsto
      (fun n ↦ ((k n+1:ℕ):ℝ)*(Real.sqrt (Real.log (W n:ℝ)))^3/Real.sqrt (W n:ℝ)) atTop (𝓝 0))
    (x : ℝ) :
    Tendsto (fun n ↦ ((positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (fun y ↦ Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ))*ringLogMassRange y) : Measure ℝ).real (Ioi x))
      atTop (𝓝 (poissonSwitchBridgeKuiperTail (x/quadraticRingBridgeScale (‖z‖^2)))) :=
  tendsto_measureReal_quadraticRingBridgeRangeLaw_tail (sq_nonneg ‖z‖) hBulk
    (tendsto_positiveRingReferenceLogMassRangeLaw_of_logWidth z hBulk k W hk hK a hW hScale) x

end NHBandPoisson
