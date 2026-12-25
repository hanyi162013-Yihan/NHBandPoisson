module

public import NHBandPoisson.UniformGammaSeriesSample
public import NHBandPoisson.PoissonSwitchBridgeEnergyInterpolatedOmittedLaw

/-! A uniform mixture of the interpolated laws supplies the divided
difference of the two transforms. Its mean is the omitted mean. -/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace NHBandPoisson.PlanarPoissonSample

private def interiorLevel (s : ℝ) : ℝ :=
  if s ∈ Ioo (0:ℝ) 1 then s else 1/2

private theorem interiorLevel_mem (s : ℝ) : interiorLevel s ∈ Ioo (0:ℝ) 1 := by
  unfold interiorLevel
  split_ifs with h
  · exact h
  · constructor <;> norm_num

private theorem measurable_interiorLevel : Measurable interiorLevel :=
  Measurable.ite measurableSet_Ioo measurable_id measurable_const

private abbrev InterpolationSource := (ℕ → ℝ) × (ℝ × ℝ)

private def interpolationSourceMeasure : Measure InterpolationSource :=
  uniformUnitLevelSeriesMeasure.prod (uniformUnitLevelMeasure.prod uniformUnitLevelMeasure)

private instance : IsProbabilityMeasure interpolationSourceMeasure :=
  inferInstanceAs (IsProbabilityMeasure
    (uniformUnitLevelSeriesMeasure.prod (uniformUnitLevelMeasure.prod uniformUnitLevelMeasure)))

private def interpolatedOmittedSample (N : ℕ) (s : ℝ) (p : InterpolationSource) : ℝ :=
  let v := interiorLevel s
  let Q (b : Bool) := gammaQuantileSample ((1-v)*poissonSwitchBridgeEnergyTwoGammaShape N b)
    (poissonSwitchBridgeEnergyTwoGammaScale N b)
  0+gammaSeriesSample (fun _ ↦ v/2) (fun k ↦ 2*poissonSwitchBridgeSineVariance (N+k)) p.1+
    (((1-v)*poissonSwitchBridgeEnergyTwoGammaShift N)+Q false p.2.1+Q true p.2.2)

set_option maxHeartbeats 4000000 in
private theorem measurable_interpolatedOmittedSample (N : ℕ) :
    Measurable (fun p : ℝ × InterpolationSource ↦ interpolatedOmittedSample N p.1 p.2) := by
  let A (p : ℝ × InterpolationSource) := interiorLevel p.1
  let a (_ : ℕ) (s : ℝ) := interiorLevel s/2
  let θ (k : ℕ) (_ : ℝ) := 2*poissonSwitchBridgeSineVariance (N+k)
  have hA : Measurable A := measurable_interiorLevel.comp measurable_fst
  let F (p : ℝ × (ℕ → ℝ)) := gammaSeriesSample (fun k ↦ a k p.1) (fun k ↦ θ k p.1) p.2
  let T (p : ℝ × InterpolationSource) := (p.1,p.2.1)
  have hF : Measurable F :=
    measurable_parametric_gammaSeriesSample (a:=a) (θ:=θ)
      (fun _ ↦ measurable_interiorLevel.div_const 2) (fun _ ↦ measurable_const)
      (fun _ s ↦ half_pos (interiorLevel_mem s).1)
      (fun k _ ↦ mul_pos (by norm_num) (poissonSwitchBridgeSineVariance_pos (N+k)))
  have hT : Measurable T := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let q (b : Bool) (s : ℝ) := (1-interiorLevel s)*poissonSwitchBridgeEnergyTwoGammaShape N b
  let r (b : Bool) (_ : ℝ) := poissonSwitchBridgeEnergyTwoGammaScale N b
  let Q (b : Bool) (p : ℝ × ℝ) := gammaQuantileSample (q b p.1) (r b p.1) p.2
  have hQ (b : Bool) : Measurable (Q b) :=
    measurable_parametric_gammaQuantileSample (a:=q b) (θ:=r b)
      ((measurable_interiorLevel.const_sub 1).mul_const _) measurable_const
      (fun s ↦ mul_pos (sub_pos.mpr (interiorLevel_mem s).2)
        (poissonSwitchBridgeEnergyTwoGammaShape_pos N b))
      (fun _ ↦ poissonSwitchBridgeEnergyTwoGammaScale_pos N b)
  have h₁ : Measurable (fun p : ℝ × InterpolationSource ↦ (p.1,p.2.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h₂ : Measurable (fun p : ℝ × InterpolationSource ↦ (p.1,p.2.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))
  change Measurable (fun p ↦ 0+(F ∘ T) p+
    (((1-A p)*poissonSwitchBridgeEnergyTwoGammaShift N)+
      (Q false ∘ fun x : ℝ × InterpolationSource ↦ (x.1,x.2.2.1)) p+
      (Q true ∘ fun x : ℝ × InterpolationSource ↦ (x.1,x.2.2.2)) p))
  exact ((hF.comp hT).const_add 0).add
    ((((hA.const_sub 1).mul_const _).add ((hQ false).comp h₁)).add ((hQ true).comp h₂))

private theorem interpolatedOmittedSample_nonneg (N : ℕ) (s : ℝ) (p : InterpolationSource) :
    0 ≤ interpolatedOmittedSample N s p := by
  have h := (interiorLevel_mem s).2
  have hQ (b : Bool) (x : ℝ) :
      0 ≤ gammaQuantileSample ((1-interiorLevel s)*poissonSwitchBridgeEnergyTwoGammaShape N b)
        (poissonSwitchBridgeEnergyTwoGammaScale N b) x :=
    gammaQuantileSample_nonneg (mul_pos (sub_pos.mpr h) (poissonSwitchBridgeEnergyTwoGammaShape_pos N b))
      (poissonSwitchBridgeEnergyTwoGammaScale_pos N b) x
  unfold interpolatedOmittedSample gammaSeriesSample nonnegativeSeriesSample
  exact add_nonneg (add_nonneg le_rfl ENNReal.toReal_nonneg)
    (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (poissonSwitchBridgeEnergyTwoGammaShift_nonneg N))
      (hQ false p.2.1)) (hQ true p.2.2))

private theorem map_interpolatedOmittedSample (N : ℕ) (s : ℝ) :
    interpolationSourceMeasure.map (interpolatedOmittedSample N s) =
      (poissonSwitchBridgeEnergyInterpolatedOmittedLaw N (interiorLevel s)
        (interiorLevel_mem s).1 (interiorLevel_mem s).2 : Measure ℝ) := by
  let v := interiorLevel s
  let d := (1-v)*poissonSwitchBridgeEnergyTwoGammaShift N
  let a (_ : ℕ) := v/2
  let θ (k : ℕ) := 2*poissonSwitchBridgeSineVariance (N+k)
  let F := gammaSeriesSample a θ
  let Q (b : Bool) := gammaQuantileSample ((1-v)*poissonSwitchBridgeEnergyTwoGammaShape N b)
    (poissonSwitchBridgeEnergyTwoGammaScale N b)
  let G (p : ℝ × ℝ) := d+Q false p.1+Q true p.2
  have hF := measurable_gammaSeriesSample a θ
  have hQ (b : Bool) : Measurable (Q b) := measurable_gammaQuantileSample
  have hG : Measurable G := (((hQ false).comp measurable_fst).const_add _).add ((hQ true).comp measurable_snd)
  have hM (b : Bool) : uniformUnitLevelMeasure.map (Q b) =
      (poissonSwitchBridgeEnergyFractionalTwoGammaComponent N v (interiorLevel_mem s).2 b : Measure ℝ) :=
    map_gammaQuantileSample_uniformUnitLevelMeasure
      (mul_pos (sub_pos.mpr (interiorLevel_mem s).2) (poissonSwitchBridgeEnergyTwoGammaShape_pos N b))
      (poissonSwitchBridgeEnergyTwoGammaScale_pos N b)
  have hM' : (uniformUnitLevelMeasure.prod uniformUnitLevelMeasure).map G =
      (poissonSwitchBridgeEnergyFractionalTwoGammaOmittedLaw N v (interiorLevel_mem s).2 : Measure ℝ) := by
    unfold G
    rw [map_prod_add_withShift_eq _ _ (hQ false) (hQ true),hM false,hM true]
    rfl
  have hMF : uniformUnitLevelSeriesMeasure.map F =
      (poissonSwitchBridgeEnergyFractionalOmittedLaw N v (interiorLevel_mem s).1 : Measure ℝ) :=
    map_gammaSeriesSample_uniformUnitLevelSeriesMeasure a θ
      (fun _ ↦ half_pos (interiorLevel_mem s).1)
      (fun k ↦ mul_pos (by norm_num) (poissonSwitchBridgeSineVariance_pos (N+k)))
  change (uniformUnitLevelSeriesMeasure.prod (uniformUnitLevelMeasure.prod uniformUnitLevelMeasure)).map
    (fun p ↦ 0+F p.1+G p.2) = _
  rw [map_prod_add_withShift_eq _ _ hF hG,hMF,hM']
  rfl

def poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(uniformUnitLevelMeasure.prod interpolationSourceMeasure).map (fun p ↦ interpolatedOmittedSample N p.1 p.2),
    ⟨by rw [Measure.map_apply (measurable_interpolatedOmittedSample N) MeasurableSet.univ,
      preimage_univ,measure_univ]⟩⟩

theorem ae_poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw N : Measure ℝ), 0 ≤ x :=
  (ae_map_iff (measurable_interpolatedOmittedSample N).aemeasurable measurableSet_Ici).mpr
    (ae_of_all _ fun p ↦ interpolatedOmittedSample_nonneg N p.1 p.2)

set_option maxHeartbeats 3500000 in
theorem integrable_id_and_mean_poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw (N : ℕ) :
    let R := (poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw N : Measure ℝ)
    Integrable id R ∧ (∫ t, t ∂R) = poissonSwitchBridgeEnergyOmittedMean N := by
  intro R
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let F (p : ℝ × InterpolationSource) := interpolatedOmittedSample N p.1 p.2
  let μ := uniformUnitLevelMeasure.prod interpolationSourceMeasure
  have hF : Measurable F := measurable_interpolatedOmittedSample N
  have h₀ (s : ℝ) : Integrable (fun p ↦ F (s,p)) interpolationSourceMeasure ∧
      (∫ p, F (s,p) ∂interpolationSourceMeasure) = m := by
    let P := poissonSwitchBridgeEnergyInterpolatedOmittedLaw N (interiorLevel s)
      (interiorLevel_mem s).1 (interiorLevel_mem s).2
    have hP := integrable_id_and_mean_poissonSwitchBridgeEnergyInterpolatedOmittedLaw N
      (interiorLevel s) (interiorLevel_mem s).1 (interiorLevel_mem s).2
    have hMap : interpolationSourceMeasure.map (fun p ↦ F (s,p)) = (P : Measure ℝ) := map_interpolatedOmittedSample N s
    have hs : Measurable (fun p ↦ F (s,p)) := hF.comp (measurable_const.prodMk measurable_id)
    have hMP : MeasurePreserving (fun p ↦ F (s,p)) interpolationSourceMeasure (P : Measure ℝ) := ⟨hs,hMap⟩
    refine ⟨hMP.integrable_comp_of_integrable hP.1,?_⟩
    have he := integral_map (μ:=interpolationSourceMeasure) hs.aemeasurable (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
    rw [hMap] at he
    exact he.symm.trans hP.2
  have hFI : Integrable F μ := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun s ↦ (h₀ s).1,?_⟩
    have he (s : ℝ) : (∫ p, ‖F (s,p)‖ ∂interpolationSourceMeasure) = m := by
      calc
        _ = ∫ p, F (s,p) ∂interpolationSourceMeasure := integral_congr_ae
          (ae_of_all _ fun p ↦ Real.norm_of_nonneg (interpolatedOmittedSample_nonneg N s p))
        _ = m := (h₀ s).2
    simp_rw [he]
    exact integrable_const m
  refine ⟨?_,?_⟩
  · change Integrable id (μ.map F)
    rw [integrable_map_measure measurable_id.aestronglyMeasurable hF.aemeasurable]
    exact hFI
  · change (∫ x, id x ∂μ.map F) = m
    rw [integral_map hF.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ p, F p ∂μ) = _
    rw [integral_prod F hFI]
    simp_rw [fun s ↦ (h₀ s).2]
    rw [integral_const,probReal_univ,one_smul]

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw
    (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, Real.exp (-u*x) ∂(poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw N : Measure ℝ)) =
      ∫ s in (0:ℝ)..1, Real.exp (s*poissonSwitchBridgeEnergyOmittedLogLaplace u N+
        (1-s)*poissonSwitchBridgeEnergyTwoGammaOmittedLogLaplace u N) := by
  let F (p : ℝ × InterpolationSource) := interpolatedOmittedSample N p.1 p.2
  let E (x : ℝ) := Real.exp (-u*x)
  let μ := uniformUnitLevelMeasure.prod interpolationSourceMeasure
  have hF : Measurable F := measurable_interpolatedOmittedSample N
  have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hI : Integrable (fun p ↦ E (F p)) μ := by
    apply Integrable.of_bound (hE.comp hF).aestronglyMeasurable 1
    exact ae_of_all _ fun p ↦ by
      change ‖E (F p)‖ ≤ 1
      rw [show ‖E (F p)‖ = E (F p) from Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
        (interpolatedOmittedSample_nonneg N p.1 p.2))
  change (∫ x, E x ∂μ.map F) = _
  rw [integral_map hF.aemeasurable hE.aestronglyMeasurable,integral_prod _ hI]
  rw [intervalIntegral.integral_of_le zero_le_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  change (∫ s, ∫ p, E (F (s,p)) ∂interpolationSourceMeasure ∂uniformUnitLevelMeasure) = _
  apply integral_congr_ae
  filter_upwards [ae_mem_Ioo_uniformUnitLevelMeasure] with s hs
  have hM : Measurable (fun p ↦ F (s,p)) := hF.comp (measurable_const.prodMk measurable_id)
  have hMap : interpolationSourceMeasure.map (fun p ↦ F (s,p)) =
      (poissonSwitchBridgeEnergyInterpolatedOmittedLaw N s hs.1 hs.2 : Measure ℝ) := by
    have he : interiorLevel s = s := ite_eq_left hs
    simpa only [he] using map_interpolatedOmittedSample N s
  rw [← integral_map hM.aemeasurable hE.aestronglyMeasurable,hMap]
  exact integral_exp_neg_mul_poissonSwitchBridgeEnergyInterpolatedOmittedLaw N s hs.1 hs.2 hu

end NHBandPoisson.PlanarPoissonSample
