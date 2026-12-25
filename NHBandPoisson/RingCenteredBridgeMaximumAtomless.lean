module

public import NHBandPoisson.PoissonSwitchBridgeMidpoint
public import NHBandPoisson.RingBlockMassBridgeCovariance
public import NHBandPoisson.ShiftedContinuousPathNormLevel

/-! Condition on the independent bridge residual. The centered midpoint
direction has finitely many zeros, and the evaluations there are
nondegenerate Gaussians. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace NHBandPoisson

theorem finite_unitIntervalBridgeMidpointTent_level (b : ℝ) :
    {t : unitInterval | unitIntervalBridgeMidpointTent t = b}.Finite := by
  let F : Set ℝ := {b / 2, 1 - b / 2}
  have hF : F.Finite := (finite_singleton _).insert _
  apply (Finite.preimage (f := Subtype.val) Subtype.val_injective.injOn hF).subset
  intro t ht
  change unitIntervalBridgeMidpointTent t = b at ht
  rw [unitIntervalBridgeMidpointTent_apply] at ht
  change (t : ℝ) ∈ F
  rcases le_total (t : ℝ) (1 - (t : ℝ)) with h | h
  · rw [min_eq_left h] at ht
    exact mem_insert_iff.mpr (Or.inl (by linarith))
  · rw [min_eq_right h] at ht
    exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (by linarith)))

open PlanarPoissonSample

set_option maxHeartbeats 4200000 in
theorem measure_quadraticRingCenteredBridgeNorm_singleton {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (a : ℝ) :
    ((quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).map norm) {a} = 0 := by
  let X := C(unitInterval, ℝ)
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure X)
  let c := quadraticRingBridgeScale q
  let S := c • unitIntervalCenteredPath
  let g := S unitIntervalBridgeMidpointTent
  let U (f : X) := f unitIntervalBridgeMidpoint
  let R := unitIntervalBridgeMidpointResidual
  let G := gaussianReal 0 (poissonSwitchVarianceRate / 4).toNNReal
  let Q := μ.map R
  let P (f : X) := (U f, R f)
  let K (p : ℝ × X) := ‖S p.2 + p.1 • g‖
  let Z := {t : unitInterval | g t = 0}
  have hc : 0 < c := quadraticRingBridgeScale_pos hq'
  have hS : Measurable S := S.continuous.measurable
  have hZ : Z.Finite := (finite_unitIntervalBridgeMidpointTent_level
    (unitIntervalPathMean unitIntervalBridgeMidpointTent)).subset fun t ht ↦ by
    change g t = 0 at ht
    have he : c * (unitIntervalBridgeMidpointTent t - unitIntervalPathMean unitIntervalBridgeMidpointTent) = 0 := by
      simpa only [g, S, smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
        unitIntervalCenteredPath_apply] using ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc.ne')
  have hRing : (quadraticRingCenteredBridgeLaw q hq hq' : Measure X) = μ.map S :=
    toMeasure_quadraticRingCenteredBridgeLaw_eq hq hq'
  have hU : Measurable U := ContinuousMap.measurable_eval _
  have hR : Measurable R := continuous_unitIntervalBridgeMidpointResidual.measurable
  have hP : Measurable P := hU.prodMk hR
  have hK : Continuous K := ((S.continuous.comp continuous_snd).add
    (continuous_fst.smul continuous_const)).norm
  have hm : μ.map U = G := poissonSwitchBrownianBridgePathLaw_map_midpoint
  have hProd : μ.map P = G.prod Q := by
    rw [← hm]
    exact indepFun_poissonSwitchBrownianBridgeMidpoint_residual.map_prod_eq_prod_map_map
      hU.aemeasurable hR.aemeasurable
  have hSplit (f : X) : S (R f) + U f • g = S f := by
    rw [← S.map_smul, ← S.map_add]
    exact congrArg S (unitIntervalBridgeMidpointResidual_add f)
  have hAvoid : ∀ᵐ f ∂Q, ∀ t ∈ Z, |S f t| ≠ a := by
    apply (ae_ball_iff hZ.countable).mpr
    intro t ht
    have ht0 : g t = 0 := ht
    have hEval : Measurable (fun f : X ↦ S f t) := (ContinuousMap.measurable_eval _).comp hS
    have hNormal : μ.map (fun f : X ↦ S f t) = gaussianReal 0 (1 / (8 * (1 - q)) : ℝ).toNNReal := by
      change μ.map ((fun f : X ↦ f t) ∘ S) = _
      rw [← Measure.map_map (ContinuousMap.measurable_eval t) hS, ← hRing]
      exact quadraticRingCenteredBridgeLaw_map_eval hq hq' t
    have hVar : 0 < 1 / (8 * (1 - q)) := by positivity
    let γ := gaussianReal 0 (1 / (8 * (1 - q)) : ℝ).toNNReal
    let : NullSingletonClass γ :=
      nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hVar).ne'
    have hScalar : ∀ᵐ x ∂γ, |x| ≠ a := by
      apply ae_iff.mpr
      have hFinite : ({a, -a} : Set ℝ).Finite := (finite_singleton _).insert _
      refine measure_mono_null ?_ (hFinite.countable.measure_zero γ)
      intro x hx
      have he : |x| = a := not_not.mp hx
      rcases le_or_gt 0 x with hx' | hx'
      · rw [abs_of_nonneg hx'] at he
        exact mem_insert_iff.mpr (Or.inl he)
      · rw [abs_of_neg hx'] at he
        exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (by linarith)))
    have hScalarMeas : MeasurableSet {x : ℝ | |x| ≠ a} :=
      (measurableSet_eq_fun continuous_abs.measurable measurable_const).compl
    have hFull : ∀ᵐ f ∂μ, |S f t| ≠ a := by
      apply (ae_map_iff hEval.aemeasurable hScalarMeas).mp
      rw [hNormal]
      exact hScalar
    have hMeas : MeasurableSet {f : X | |S f t| ≠ a} :=
      (measurableSet_eq_fun (continuous_abs.measurable.comp hEval) measurable_const).compl
    apply (ae_map_iff hR.aemeasurable hMeas).mpr
    filter_upwards [hFull] with f hf
    have he := congrArg (fun p : X ↦ p t) (hSplit f)
    change (S (R f) + U f • g) t = S f t at he
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, ht0, mul_zero, add_zero] at he
    change |S (R f) t| ≠ a
    rwa [he]
  have hReconstruct : K ∘ P = norm ∘ S := funext fun f ↦ congrArg norm (hSplit f)
  rw [hRing, Measure.map_map continuous_norm.measurable hS, ← hReconstruct,
    ← Measure.map_map hK.measurable hP, hProd, Measure.map_apply hK.measurable (measurableSet_singleton a),
    Measure.prod_apply_symm (hK.measurable (measurableSet_singleton a))]
  have hG : NullSingletonClass G :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr (div_pos poissonSwitchVarianceRate_pos (by norm_num))).ne'
  rw [← lintegral_zero (μ := Q)]
  apply lintegral_congr_ae
  filter_upwards [hAvoid] with f hf
  exact (finite_shiftedContinuousPath_norm_level (S f) g a hf).countable.measure_zero G

end NHBandPoisson
