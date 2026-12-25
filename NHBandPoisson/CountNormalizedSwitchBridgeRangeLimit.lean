module

public import NHBandPoisson.BulkGrowingCountNormalizedSwitchBridgeExtremePair
public import NHBandPoisson.SwitchBridgeRangeLimit

/-! The count-normalized range is the sum of the two count-normalized
signed extrema. Its limit is the Kuiper law at the rescaled variance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

namespace PlanarPoissonSample

def poissonCountNormalizedRawSwitchBridgeRange (n : ℕ) (p : State) : ℝ :=
  (poissonCountNormalizedRawSwitchBridgeExtremePair n p).1+
    (poissonCountNormalizedRawSwitchBridgeExtremePair n p).2

theorem poissonCountNormalizedRawSwitchBridgeRange_eq_csSup_sub_csInf (n : ℕ) (p : State) :
    poissonCountNormalizedRawSwitchBridgeRange n p =
      sSup (range fun t ↦ poissonCountNormalizedRawSwitchBridgeProfile n p t)-
        sInf (range fun t ↦ poissonCountNormalizedRawSwitchBridgeProfile n p t) := by
  rw [poissonCountNormalizedRawSwitchBridgeRange,poissonCountNormalizedRawSwitchBridgeExtremePair_eq_csSup]
  exact congrArg (sSup (range fun t ↦ poissonCountNormalizedRawSwitchBridgeProfile n p t)+·)
    (sSup_range_neg_eq_neg_sInf _)

theorem measurable_poissonCountNormalizedRawSwitchBridgeRange (n : ℕ) :
    Measurable (poissonCountNormalizedRawSwitchBridgeRange n) :=
  (measurable_fst.add measurable_snd).comp (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n)

def poissonCountNormalizedSwitchBridgeRangeLimitLaw : ProbabilityMeasure ℝ :=
  poissonCountNormalizedSwitchBridgeExtremePairLimitLaw.map (fun p ↦ p.1+p.2)

theorem poissonCountNormalizedSwitchBridgeRangeLimitLaw_eq_scaled :
    poissonCountNormalizedSwitchBridgeRangeLimitLaw =
      poissonSwitchBrownianBridgeRangeLaw.map (fun x ↦ (Real.sqrt (4/Real.pi))⁻¹*x) := by
  apply ProbabilityMeasure.toMeasure_injective
  let Q := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
  let c := (Real.sqrt (4/Real.pi))⁻¹
  let S (p : ℝ × ℝ) := p.1+p.2
  have hS : Measurable S := measurable_fst.add measurable_snd
  have hC : Measurable (fun p : ℝ × ℝ ↦ c • p) := (continuous_id.const_smul c).measurable
  have hM : Measurable (fun x : ℝ ↦ c*x) := measurable_id.const_mul c
  change (Q.map (fun p : ℝ × ℝ ↦ c • p)).map S = (Q.map S).map (fun x : ℝ ↦ c*x)
  rw [Measure.map_map hS hC,Measure.map_map hM hS]
  congr 1
  funext p
  change c*p.1+c*p.2 = c*(p.1+p.2)
  rw [mul_add]

theorem tendsto_poissonCountNormalizedRawSwitchBridgeRangeLaw :
    Tendsto (fun n ↦ observationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeRange n))
      atTop (𝓝 poissonCountNormalizedSwitchBridgeRangeLimitLaw) := by
  let S (p : ℝ × ℝ) := p.1+p.2
  have hS : Continuous S := continuous_fst.add continuous_snd
  refine ((ProbabilityMeasure.continuous_map hS).continuousAt.tendsto.comp
    tendsto_poissonCountNormalizedRawSwitchBridgeExtremePairLaw).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (law.map (poissonCountNormalizedRawSwitchBridgeExtremePair n)).map S =
    law.map (poissonCountNormalizedRawSwitchBridgeRange n)
  rw [Measure.map_map hS.measurable (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n)]
  rfl

def poissonCountNormalizedSwitchBridgeKuiperTail (x : ℝ) : ℝ :=
  poissonSwitchBridgeKuiperTail (x*Real.sqrt (4/Real.pi))

theorem measureReal_poissonCountNormalizedSwitchBridgeRangeLimitLaw_Ioi (x : ℝ) :
    (poissonCountNormalizedSwitchBridgeRangeLimitLaw : Measure ℝ).real (Ioi x) =
      poissonCountNormalizedSwitchBridgeKuiperTail x := by
  let s := Real.sqrt (4/Real.pi)
  have hs : 0 < s := by unfold s; positivity
  have he : (fun y : ℝ ↦ s⁻¹*y) ⁻¹' Ioi x = Ioi (x*s) := by
    ext y
    change x < s⁻¹*y ↔ x*s < y
    rw [inv_mul_eq_div,lt_div_iff₀ hs]
  have hM : Measurable (fun y : ℝ ↦ s⁻¹*y) := measurable_id.const_mul _
  rw [poissonCountNormalizedSwitchBridgeRangeLimitLaw_eq_scaled,ProbabilityMeasure.toMeasure_map,
    measureReal_def,Measure.map_apply hM measurableSet_Ioi,he,← measureReal_def,
    measureReal_poissonSwitchBrownianBridgeRangeLaw_Ioi]
  rfl

theorem measure_poissonCountNormalizedSwitchBridgeRangeLimitLaw_singleton (x : ℝ) :
    (poissonCountNormalizedSwitchBridgeRangeLimitLaw : Measure ℝ) {x} = 0 := by
  let s := Real.sqrt (4/Real.pi)
  have hs : 0 < s := by unfold s; positivity
  have he : (fun y : ℝ ↦ s⁻¹*y) ⁻¹' {x} = {x*s} := by
    ext y
    change s⁻¹*y = x ↔ y = x*s
    rw [inv_mul_eq_div,div_eq_iff hs.ne']
  have hM : Measurable (fun y : ℝ ↦ s⁻¹*y) := measurable_id.const_mul _
  rw [poissonCountNormalizedSwitchBridgeRangeLimitLaw_eq_scaled,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hM (measurableSet_singleton _),he,measure_poissonSwitchBrownianBridgeRangeLaw_singleton]

theorem tendsto_measureReal_poissonCountNormalizedRawSwitchBridgeRange_gt (x : ℝ) :
    Tendsto (fun n ↦ law.real {p | x < poissonCountNormalizedRawSwitchBridgeRange n p}) atTop
      (𝓝 (poissonCountNormalizedSwitchBridgeKuiperTail x)) := by
  rw [← measureReal_poissonCountNormalizedSwitchBridgeRangeLimitLaw_Ioi]
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null tendsto_poissonCountNormalizedRawSwitchBridgeRangeLaw
    (measure_poissonCountNormalizedSwitchBridgeRangeLimitLaw_singleton x)).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal
    (Measure.map_apply (measurable_poissonCountNormalizedRawSwitchBridgeRange n) measurableSet_Ioi)

end PlanarPoissonSample

def bandJointCountNormalizedRawSwitchBridgeRange {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ :=
  (bandJointCountNormalizedRawSwitchBridgeExtremePair s z r A v).1+
    (bandJointCountNormalizedRawSwitchBridgeExtremePair s z r A v).2

theorem bandJointCountNormalizedRawSwitchBridgeRange_eq_csSup_sub_csInf {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandJointCountNormalizedRawSwitchBridgeRange s z r A v =
      sSup (range fun t ↦ bandJointCountNormalizedRawSwitchBridgeProfile s z r A v t)-
        sInf (range fun t ↦ bandJointCountNormalizedRawSwitchBridgeProfile s z r A v t) := by
  rw [bandJointCountNormalizedRawSwitchBridgeRange,bandJointCountNormalizedRawSwitchBridgeExtremePair_eq_csSup _ _ _ _ _ hFin]
  exact congrArg (sSup (range fun t ↦ bandJointCountNormalizedRawSwitchBridgeProfile s z r A v t)+·)
    (sSup_range_neg_eq_neg_sInf _)

theorem measurable_bandJointCountNormalizedRawSwitchBridgeRange {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointCountNormalizedRawSwitchBridgeRange (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun v ↦ (measurable_fst.add measurable_snd).comp
    ((measurable_pi_apply v).comp (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair _ _ _))

def bandJointCountNormalizedRawSwitchBridgeRangeLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure (Bool → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointCountNormalizedRawSwitchBridgeRange s z r)

def poissonDiagonalCountNormalizedSwitchBridgeRangeLaw : ProbabilityMeasure (Bool → ℝ) :=
  poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw.map
    (fun (g : Bool → ℝ × ℝ) (v : Bool) ↦ (g v).1+(g v).2)

theorem tendsto_bandJointCountNormalizedRawSwitchBridgeRangeLaw_of_extremePair
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointCountNormalizedRawSwitchBridgeExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw)) :
    Tendsto (fun n ↦ bandJointCountNormalizedRawSwitchBridgeRangeLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeRangeLaw) := by
  let K (g : Bool → ℝ × ℝ) (v : Bool) := (g v).1+(g v).2
  have hK : Continuous K := continuous_pi fun v ↦ (continuous_fst.add continuous_snd).comp (continuous_apply v)
  refine ((ProbabilityMeasure.continuous_map hK).continuousAt.tendsto.comp hLaw).congr
    fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let R := bandJointCountNormalizedRawSwitchBridgeExtremePair (W:=W n) (L:=L n) (s n) (z n) (r n)
  let μ := matrixLaw (W n) (L n)
  change (μ.map R).map K = μ.map (bandJointCountNormalizedRawSwitchBridgeRange (s n) (z n) (r n))
  rw [Measure.map_map hK.measurable (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair _ _ _)]
  rfl

theorem poissonDiagonalCountNormalizedSwitchBridgeRangeLaw_eval (v : Bool) :
    poissonDiagonalCountNormalizedSwitchBridgeRangeLaw.map (fun g ↦ g v) =
      poissonCountNormalizedSwitchBridgeRangeLimitLaw := by
  unfold poissonCountNormalizedSwitchBridgeRangeLimitLaw
  rw [← poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw_eval v]
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw : Measure (Bool → ℝ × ℝ))
  let K (g : Bool → ℝ × ℝ) (v : Bool) := (g v).1+(g v).2
  let S (p : ℝ × ℝ) := p.1+p.2
  have hK : Continuous K := continuous_pi fun i ↦ (continuous_fst.add continuous_snd).comp (continuous_apply i)
  have hS : Measurable S := measurable_fst.add measurable_snd
  change (μ.map K).map (fun g : Bool → ℝ ↦ g v) = (μ.map (fun g : Bool → ℝ × ℝ ↦ g v)).map S
  rw [Measure.map_map (measurable_pi_apply v) hK.measurable,Measure.map_map hS (measurable_pi_apply v)]
  rfl

theorem tendsto_measureReal_bandCountNormalizedRawSwitchBridgeRange_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointCountNormalizedRawSwitchBridgeRangeLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeRangeLaw))
    (v : Bool) (x : ℝ) :
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
      {A | x < bandJointCountNormalizedRawSwitchBridgeRange (s n) (z n) (r n) A v})
      atTop (𝓝 (poissonCountNormalizedSwitchBridgeKuiperTail x)) := by
  have h := (ProbabilityMeasure.continuous_map (continuous_apply v)).continuousAt.tendsto.comp hLaw
  rw [poissonDiagonalCountNormalizedSwitchBridgeRangeLaw_eval] at h
  rw [← measureReal_poissonCountNormalizedSwitchBridgeRangeLimitLaw_Ioi]
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null h
    (measure_poissonCountNormalizedSwitchBridgeRangeLimitLaw_singleton x)).congr fun n ↦ ?_
  let R := bandJointCountNormalizedRawSwitchBridgeRange (W:=W n) (L:=L n) (s n) (z n) (r n)
  let μ := matrixLaw (W n) (L n)
  have hR : Measurable R := measurable_bandJointCountNormalizedRawSwitchBridgeRange _ _ _
  change ((μ.map R).map (fun g : Bool → ℝ ↦ g v)).real (Ioi x) = μ.real {A | x < R A v}
  rw [Measure.map_map (measurable_pi_apply v) hR]
  exact congrArg ENNReal.toReal (Measure.map_apply ((measurable_pi_apply v).comp hR) measurableSet_Ioi)

end NHBandPoisson
