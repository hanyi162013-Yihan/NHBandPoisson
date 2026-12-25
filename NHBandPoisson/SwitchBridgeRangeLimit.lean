module

public import NHBandPoisson.BulkGrowingRawSwitchBridgeExtremePair
public import NHBandPoisson.SwitchBridgeMaximumTail
public import NHBandPoisson.PoissonSwitchBridgeKuiperLaw

/-! The range of the raw discrepancy is the sum of its two signed
maxima. Its exceedance probability converges to the Kuiper tail. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Pointwise Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem sSup_range_neg_eq_neg_sInf {ι : Type*} (g : ι → ℝ) :
    sSup (range fun t ↦ -g t) = -sInf (range g) := by
  have h : range (fun t ↦ -g t) = -range g := by
    ext z
    rw [Set.mem_neg]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t,by simp⟩
    · rintro ⟨t,ht⟩
      refine ⟨t,?_⟩
      change -g t = z
      rw [ht,neg_neg]
  rw [h,Real.sSup_neg]

namespace PlanarPoissonSample

def poissonRawSwitchBridgeRange (n : ℕ) (p : State) : ℝ :=
  (poissonRawSwitchBridgeExtremePair n p).1+(poissonRawSwitchBridgeExtremePair n p).2

theorem poissonRawSwitchBridgeRange_eq_csSup_sub_csInf (n : ℕ) (p : State) :
    poissonRawSwitchBridgeRange n p =
      sSup (range fun t ↦ poissonRawSwitchBridgeProfile n p t)-
        sInf (range fun t ↦ poissonRawSwitchBridgeProfile n p t) := by
  rw [poissonRawSwitchBridgeRange,poissonRawSwitchBridgeExtremePair_eq_csSup]
  exact congrArg (sSup (range fun t ↦ poissonRawSwitchBridgeProfile n p t)+·)
    (sSup_range_neg_eq_neg_sInf _)

theorem measurable_poissonRawSwitchBridgeRange (n : ℕ) :
    Measurable (poissonRawSwitchBridgeRange n) :=
  (measurable_fst.add measurable_snd).comp (measurable_poissonRawSwitchBridgeExtremePair n)

theorem tendsto_poissonRawSwitchBridgeRangeLaw :
    Tendsto (fun n ↦ observationLaw law (measurable_poissonRawSwitchBridgeRange n))
      atTop (𝓝 poissonSwitchBrownianBridgeRangeLaw) := by
  let K (p : ℝ × ℝ) := p.1+p.2
  have hK : Continuous K := continuous_fst.add continuous_snd
  refine ((ProbabilityMeasure.continuous_map hK).continuousAt.tendsto.comp
    tendsto_poissonRawSwitchBridgeExtremePairLaw).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (law.map (poissonRawSwitchBridgeExtremePair n)).map K = law.map (poissonRawSwitchBridgeRange n)
  rw [Measure.map_map hK.measurable (measurable_poissonRawSwitchBridgeExtremePair n)]
  rfl

theorem tendsto_measureReal_poissonRawSwitchBridgeRange_gt (x : ℝ) :
    Tendsto (fun n ↦ law.real {p | x < poissonRawSwitchBridgeRange n p}) atTop
      (𝓝 (poissonSwitchBridgeKuiperTail x)) := by
  rw [← measureReal_poissonSwitchBrownianBridgeRangeLaw_Ioi]
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null tendsto_poissonRawSwitchBridgeRangeLaw
    (measure_poissonSwitchBrownianBridgeRangeLaw_singleton x)).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal (Measure.map_apply (measurable_poissonRawSwitchBridgeRange n) measurableSet_Ioi)

end PlanarPoissonSample

def bandJointRawSwitchBridgeRange {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ :=
  (bandJointRawSwitchBridgeExtremePair s z r A v).1+(bandJointRawSwitchBridgeExtremePair s z r A v).2

theorem bandJointRawSwitchBridgeRange_eq_csSup_sub_csInf {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℕ) (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandJointRawSwitchBridgeRange s z r A v =
      sSup (range fun t ↦ bandJointRawSwitchBridgeProfile s z r A v t)-
        sInf (range fun t ↦ bandJointRawSwitchBridgeProfile s z r A v t) := by
  rw [bandJointRawSwitchBridgeRange,bandJointRawSwitchBridgeExtremePair_eq_csSup _ _ _ _ _ hFin]
  exact congrArg (sSup (range fun t ↦ bandJointRawSwitchBridgeProfile s z r A v t)+·)
    (sSup_range_neg_eq_neg_sInf _)

theorem measurable_bandJointRawSwitchBridgeRange {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointRawSwitchBridgeRange (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun v ↦ (measurable_fst.add measurable_snd).comp
    ((measurable_pi_apply v).comp (measurable_bandJointRawSwitchBridgeExtremePair _ _ _))

def bandJointRawSwitchBridgeRangeLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) : ProbabilityMeasure (Bool → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointRawSwitchBridgeRange s z r)

def poissonDiagonalSwitchBridgeRangeLaw : ProbabilityMeasure (Bool → ℝ) :=
  poissonSwitchBrownianBridgeRangeLaw.map (fun (x : ℝ) (_ : Bool) ↦ x)

theorem tendsto_bandJointRawSwitchBridgeRangeLaw_of_extremePair
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointRawSwitchBridgeExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchBridgeExtremePairLaw)) :
    Tendsto (fun n ↦ bandJointRawSwitchBridgeRangeLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchBridgeRangeLaw) := by
  let d (p : ℝ × ℝ) (_ : Bool) := p
  let e (x : ℝ) (_ : Bool) := x
  let J (p : ℝ × ℝ) := p.1+p.2
  let K (g : Bool → ℝ × ℝ) (v : Bool) := J (g v)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have he : Continuous e := continuous_pi fun _ ↦ continuous_id
  have hJ : Continuous J := continuous_fst.add continuous_snd
  have hK : Continuous K := continuous_pi fun v ↦ hJ.comp (continuous_apply v)
  have hEq : poissonDiagonalSwitchBridgeExtremePairLaw.map K = poissonDiagonalSwitchBridgeRangeLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    let μ := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
    change (μ.map d).map K = (μ.map J).map e
    rw [Measure.map_map hK.measurable hd.measurable,Measure.map_map he.measurable hJ.measurable]
    rfl
  have h := (ProbabilityMeasure.continuous_map hK).continuousAt.tendsto.comp hLaw
  rw [hEq] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let R := bandJointRawSwitchBridgeExtremePair (W:=W n) (L:=L n) (s n) (z n) (r n)
  let μ := matrixLaw (W n) (L n)
  change (μ.map R).map K = μ.map (bandJointRawSwitchBridgeRange (s n) (z n) (r n))
  rw [Measure.map_map hK.measurable (measurable_bandJointRawSwitchBridgeExtremePair _ _ _)]
  rfl

theorem poissonDiagonalSwitchBridgeRangeLaw_eval (v : Bool) :
    poissonDiagonalSwitchBridgeRangeLaw.map (fun g ↦ g v) = poissonSwitchBrownianBridgeRangeLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)
  let d (x : ℝ) (_ : Bool) := x
  have hd : Measurable d := (continuous_pi fun _ ↦ continuous_id).measurable
  change (μ.map d).map (fun g : Bool → ℝ ↦ g v) = μ
  rw [Measure.map_map (measurable_pi_apply v) hd]
  exact Measure.map_id

theorem tendsto_measureReal_bandRawSwitchBridgeRange_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointRawSwitchBridgeRangeLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchBridgeRangeLaw))
    (v : Bool) (x : ℝ) :
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A | x < bandJointRawSwitchBridgeRange (s n) (z n) (r n) A v})
      atTop (𝓝 (poissonSwitchBridgeKuiperTail x)) := by
  have h := (ProbabilityMeasure.continuous_map (continuous_apply v)).continuousAt.tendsto.comp hLaw
  rw [poissonDiagonalSwitchBridgeRangeLaw_eval] at h
  rw [← measureReal_poissonSwitchBrownianBridgeRangeLaw_Ioi]
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null h
    (measure_poissonSwitchBrownianBridgeRangeLaw_singleton x)).congr fun n ↦ ?_
  let R := bandJointRawSwitchBridgeRange (W:=W n) (L:=L n) (s n) (z n) (r n)
  let μ := matrixLaw (W n) (L n)
  have hR : Measurable R := measurable_bandJointRawSwitchBridgeRange _ _ _
  change ((μ.map R).map (fun g : Bool → ℝ ↦ g v)).real (Ioi x) = μ.real {A | x < R A v}
  rw [Measure.map_map (measurable_pi_apply v) hR]
  exact congrArg ENNReal.toReal (Measure.map_apply ((measurable_pi_apply v).comp hR) measurableSet_Ioi)

end NHBandPoisson
