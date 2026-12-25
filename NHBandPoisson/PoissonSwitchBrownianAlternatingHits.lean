module

public import NHBandPoisson.PoissonSwitchBrownianHitReflection
public import NHBandPoisson.PoissonSwitchBrownianUpperMaximum
public import NHBandPoisson.UnitIntervalAlternatingReflection

/-! Repeated reflection turns an alternating crossing event with an
endpoint near the original center into a Gaussian endpoint band. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem measureReal_poissonSwitchBrownianPathLaw_alternating_hits_endpoint_band_step_offset
    {a c d ε : ℝ} (ha : 0 < a) (hc : 0 ≤ c+a) (hε : ε ≤ a-|d|) (n : ℕ) :
    let Q := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
    Q.real (unitIntervalAlternatingHitSet a c (n+1) true ∩ unitIntervalEndpointBand (c+d) ε) =
      Q.real (unitIntervalAlternatingHitSet a (c+2*a) n true ∩ unitIntervalEndpointBand (c+2*a-d) ε) := by
  intro Q
  let R := unitIntervalReflectFirstHit (c+a)
  let A := unitIntervalAlternatingHitSet a c (n+1) true ∩ unitIntervalEndpointBand (c+d) ε
  let B := unitIntervalAlternatingHitSet a (c+2*a) n true ∩ unitIntervalEndpointBand (c+2*a-d) ε
  have hB : MeasurableSet B := (isClosed_unitIntervalAlternatingHitSet _ _ _ _).measurableSet.inter
    (measurableSet_unitIntervalEndpointBand _ _)
  have hAE : A =ᵐ[Q] R ⁻¹' B := by
    filter_upwards [ae_poissonSwitchBrownianPathLaw_eval_zero] with f hf
    have hStart : f 0 ≤ c+a := hf ▸ hc
    exact propext (unitIntervalAlternatingHitSet_mem_inter_endpointBand_iff_reflect_offset ha hε n hStart)
  change Q.real A = Q.real B
  rw [measureReal_congr hAE]
  exact (measurePreserving_poissonSwitchBrownianPathLaw_reflectFirstHit (c+a)).measureReal_preimage hB.nullMeasurableSet

theorem measureReal_poissonSwitchBrownianPathLaw_alternating_hits_endpoint_band_step
    {a c ε : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hε : ε ≤ a) (n : ℕ) :
    let Q := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
    Q.real (unitIntervalAlternatingHitSet a c (n+1) true ∩ unitIntervalEndpointBand c ε) =
      Q.real (unitIntervalAlternatingHitSet a (c+2*a) n true ∩ unitIntervalEndpointBand (c+2*a) ε) := by
  simpa only [abs_zero,sub_zero,add_zero] using
    measureReal_poissonSwitchBrownianPathLaw_alternating_hits_endpoint_band_step_offset
      (c:=c) (d:=0) ha (by linarith) (by simpa only [abs_zero,sub_zero] using hε) n

theorem measureReal_poissonSwitchBrownianPathLaw_alternating_hits_endpoint_band_offset
    {a c d ε : ℝ} (ha : 0 < a) (hc : 0 ≤ c+a) (hε : ε ≤ a-|d|) (n : ℕ) :
    let Q := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
    Q.real (unitIntervalAlternatingHitSet a c n true ∩ unitIntervalEndpointBand (c+d) ε) =
      Q.real (unitIntervalEndpointBand (c+2*(n:ℝ)*a+(-1:ℝ)^n*d) ε) := by
  intro Q
  induction n generalizing c d with
  | zero =>
    have h : unitIntervalAlternatingHitSet a c 0 true = univ := rfl
    simp [h]
  | succ n ih =>
    rw [measureReal_poissonSwitchBrownianPathLaw_alternating_hits_endpoint_band_step_offset ha hc hε,
      show c+2*a-d = c+2*a+(-d) by ring,
      ih (c:=c+2*a) (d:=-d) (by linarith) (by simpa only [abs_neg] using hε)]
    congr 2
    push_cast
    rw [pow_succ]
    ring

theorem measureReal_poissonSwitchBrownianPathLaw_alternating_hits_endpoint_band
    {a c ε : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hε : ε ≤ a) (n : ℕ) :
    let Q := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
    Q.real (unitIntervalAlternatingHitSet a c n true ∩ unitIntervalEndpointBand c ε) =
      Q.real (unitIntervalEndpointBand (c+2*(n:ℝ)*a) ε) := by
  simpa only [abs_zero,sub_zero,add_zero,mul_zero] using
    measureReal_poissonSwitchBrownianPathLaw_alternating_hits_endpoint_band_offset
      (c:=c) (d:=0) ha (by linarith) (by simpa only [abs_zero,sub_zero] using hε) n

theorem unitIntervalEndpointBand_eq_preimage (c ε : ℝ) :
    unitIntervalEndpointBand c ε = (fun f : C(unitInterval, ℝ) ↦ f 1) ⁻¹' Ioo (c-ε) (c+ε) := by
  ext f
  change |f 1-c| < ε ↔ (c-ε < f 1 ∧ f 1 < c+ε)
  rw [abs_lt]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem measureReal_poissonSwitchBrownianPathLaw_endpointBand (c ε : ℝ) :
    (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).real (unitIntervalEndpointBand c ε) =
      (poissonSwitchGaussianLimitLaw : Measure ℝ).real (Ioo (c-ε) (c+ε)) := by
  rw [unitIntervalEndpointBand_eq_preimage,Measure.real,← Measure.map_apply
    (ContinuousMap.measurable_eval (1:unitInterval)) measurableSet_Ioo]
  have he := congrArg ProbabilityMeasure.toMeasure poissonSwitchBrownianPathLaw_eval_one
  exact congrArg ENNReal.toReal (congrArg (fun μ : Measure ℝ ↦ μ (Ioo (c-ε) (c+ε))) he)

end NHBandPoisson.PlanarPoissonSample
