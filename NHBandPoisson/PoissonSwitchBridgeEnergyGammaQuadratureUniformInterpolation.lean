module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw
public import NHBandPoisson.UnitIntervalInteriorLevel

/-! A uniform mixture of the interpolated omitted laws realizes
the exponential divided difference as a probability transform. -/

public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace NHBandPoisson.PlanarPoissonSample

private abbrev InterpolationSource (N : ℕ) {d : ℕ} (hd : 0 < d) :=
  (ℕ → ℝ) × (PoissonSwitchBridgeEnergyGammaQuadratureNode N hd → ℝ)

private def interpolationSourceMeasure (N : ℕ) {d : ℕ} (hd : 0 < d) :
    Measure (InterpolationSource N hd) :=
  uniformUnitLevelSeriesMeasure.prod
    (uniformUnitLevelProductMeasure (PoissonSwitchBridgeEnergyGammaQuadratureNode N hd))

private instance interpolationSourceMeasure_probability (N : ℕ) {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (interpolationSourceMeasure N hd) := inferInstanceAs
  (IsProbabilityMeasure (uniformUnitLevelSeriesMeasure.prod
    (uniformUnitLevelProductMeasure (PoissonSwitchBridgeEnergyGammaQuadratureNode N hd))))

private def interpolatedSample (N : ℕ) {d : ℕ} (hd : 0 < d) (s : ℝ) (p : InterpolationSource N hd) : ℝ :=
  let v := unitIntervalInteriorLevel s
  let α := poissonSwitchBridgeEnergyGammaQuadratureShape (N:=N) (hd:=hd)
  let θ := poissonSwitchBridgeEnergyGammaQuadratureScale (N:=N) (hd:=hd)
  let δ := poissonSwitchBridgeEnergyGammaQuadratureShift N hd
  0+gammaSeriesSample (fun _ ↦ v/2) (fun k ↦ 2*poissonSwitchBridgeTailSineVariance N k) p.1+
    ((1-v)*δ+gammaFiniteSumSample (fun x ↦ (1-v)*α x) θ p.2)

set_option maxHeartbeats 4000000 in
private theorem measurable_interpolatedSample (N : ℕ) {d : ℕ} (hd : 0 < d) :
    Measurable (fun p : ℝ × InterpolationSource N hd ↦ interpolatedSample N hd p.1 p.2) := by
  let A (p : ℝ × InterpolationSource N hd) := unitIntervalInteriorLevel p.1
  let a (_ : ℕ) (s : ℝ) := unitIntervalInteriorLevel s/2
  let θ (k : ℕ) (_ : ℝ) := 2*poissonSwitchBridgeTailSineVariance N k
  let I := PoissonSwitchBridgeEnergyGammaQuadratureNode N hd
  let c (i : I) (s : ℝ) := (1-unitIntervalInteriorLevel s)*poissonSwitchBridgeEnergyGammaQuadratureShape i
  let r (i : I) (_ : ℝ) := poissonSwitchBridgeEnergyGammaQuadratureScale i
  let F (p : ℝ × (ℕ → ℝ)) := gammaSeriesSample (fun k ↦ a k p.1) (fun k ↦ θ k p.1) p.2
  let G (p : ℝ × (I → ℝ)) := gammaFiniteSumSample (fun i ↦ c i p.1) (fun i ↦ r i p.1) p.2
  let T (p : ℝ × InterpolationSource N hd) := (p.1,p.2.1)
  let U (p : ℝ × InterpolationSource N hd) := (p.1,p.2.2)
  have hA : Measurable A := measurable_unitIntervalInteriorLevel.comp measurable_fst
  have hF : Measurable F := measurable_parametric_gammaSeriesSample (a:=a) (θ:=θ)
    (fun _ ↦ measurable_unitIntervalInteriorLevel.div_const 2) (fun _ ↦ measurable_const)
    (fun _ s ↦ half_pos (unitIntervalInteriorLevel_mem s).1)
    (fun k _ ↦ mul_pos two_pos (poissonSwitchBridgeSineVariance_pos (N+k)))
  have hG : Measurable G := measurable_parametric_gammaFiniteSumSample (a:=c) (θ:=r)
    (fun _ ↦ (measurable_unitIntervalInteriorLevel.const_sub 1).mul_const _) (fun _ ↦ measurable_const)
    (fun i s ↦ mul_pos (sub_pos.mpr (unitIntervalInteriorLevel_mem s).2)
      (poissonSwitchBridgeEnergyGammaQuadratureShape_pos i))
    (fun i _ ↦ poissonSwitchBridgeEnergyGammaQuadratureScale_pos i)
  have hT : Measurable T := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hU : Measurable U := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  change Measurable (fun p ↦ 0+(F ∘ T) p+
    (((1-A p)*poissonSwitchBridgeEnergyGammaQuadratureShift N hd)+(G ∘ U) p))
  exact ((hF.comp hT).const_add 0).add (((hA.const_sub 1).mul_const _).add (hG.comp hU))

private theorem interpolatedSample_nonneg (N : ℕ) {d : ℕ} (hd : 0 < d) (s : ℝ) (p : InterpolationSource N hd) :
    0 ≤ interpolatedSample N hd s p := by
  have hs := (unitIntervalInteriorLevel_mem s).2
  have h := gammaFiniteSumSample_nonneg
    (fun x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd ↦
      (1-unitIntervalInteriorLevel s)*poissonSwitchBridgeEnergyGammaQuadratureShape x)
    _ (fun x ↦ mul_pos (sub_pos.mpr hs) (poissonSwitchBridgeEnergyGammaQuadratureShape_pos x))
    poissonSwitchBridgeEnergyGammaQuadratureScale_pos p.2
  unfold interpolatedSample gammaSeriesSample nonnegativeSeriesSample
  exact add_nonneg (add_nonneg le_rfl ENNReal.toReal_nonneg)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hs.le)
      (poissonSwitchBridgeEnergyGammaQuadratureShift_pos N hd).le) h)

private theorem map_interpolatedSample (N : ℕ) {d : ℕ} (hd : 0 < d) (s : ℝ) :
    (interpolationSourceMeasure N hd).map (interpolatedSample N hd s) =
      (poissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw N hd (unitIntervalInteriorLevel s)
        (unitIntervalInteriorLevel_mem s).1 (unitIntervalInteriorLevel_mem s).2 : Measure ℝ) := by
  let v := unitIntervalInteriorLevel s
  let I := PoissonSwitchBridgeEnergyGammaQuadratureNode N hd
  let δ := (1-v)*poissonSwitchBridgeEnergyGammaQuadratureShift N hd
  let a (_ : ℕ) := v/2
  let θ (k : ℕ) := 2*poissonSwitchBridgeTailSineVariance N k
  let α (i : I) := (1-v)*poissonSwitchBridgeEnergyGammaQuadratureShape i
  let r (i : I) := poissonSwitchBridgeEnergyGammaQuadratureScale i
  let F := gammaSeriesSample a θ
  let G (ω : I → ℝ) := δ+gammaFiniteSumSample α r ω
  have hF : Measurable F := measurable_gammaSeriesSample a θ
  have hG : Measurable G := (measurable_gammaFiniteSumSample α r).const_add δ
  have hFM : uniformUnitLevelSeriesMeasure.map F =
      (poissonSwitchBridgeEnergyFractionalOmittedLaw N v (unitIntervalInteriorLevel_mem s).1 : Measure ℝ) :=
    map_gammaSeriesSample_uniformUnitLevelSeriesMeasure a θ
      (fun _ ↦ half_pos (unitIntervalInteriorLevel_mem s).1)
      (fun k ↦ mul_pos two_pos (poissonSwitchBridgeSineVariance_pos (N+k)))
  have hGM : (uniformUnitLevelProductMeasure I).map G =
      (poissonSwitchBridgeEnergyGammaQuadratureFractionalRemainderLaw N hd v (unitIntervalInteriorLevel_mem s).2 : Measure ℝ) :=
    map_gammaFiniteSumSample_uniformUnitLevelProductMeasure δ α r
      (fun i ↦ mul_pos (sub_pos.mpr (unitIntervalInteriorLevel_mem s).2)
        (poissonSwitchBridgeEnergyGammaQuadratureShape_pos i)) poissonSwitchBridgeEnergyGammaQuadratureScale_pos
  change (uniformUnitLevelSeriesMeasure.prod (uniformUnitLevelProductMeasure I)).map
    (fun p ↦ 0+F p.1+G p.2) = _
  rw [map_prod_add_withShift_eq _ _ hF hG,hFM,hGM]
  rfl

def poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ProbabilityMeasure ℝ :=
  ⟨(uniformUnitLevelMeasure.prod (interpolationSourceMeasure N hd)).map
    (fun p ↦ interpolatedSample N hd p.1 p.2),
    ⟨by rw [Measure.map_apply (measurable_interpolatedSample N hd) MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

theorem ae_poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw_nonneg (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw N hd : Measure ℝ), 0 ≤ x :=
  (ae_map_iff (measurable_interpolatedSample N hd).aemeasurable measurableSet_Ici).mpr
    (ae_of_all _ fun p ↦ interpolatedSample_nonneg N hd p.1 p.2)

set_option maxHeartbeats 3800000 in
theorem integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) :
    let R := (poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw N hd : Measure ℝ)
    Integrable id R ∧ (∫ t, t ∂R) = poissonSwitchBridgeEnergyOmittedMean N := by
  intro R
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let ν := interpolationSourceMeasure N hd
  let μ := uniformUnitLevelMeasure.prod ν
  let F (p : ℝ × InterpolationSource N hd) := interpolatedSample N hd p.1 p.2
  have hF : Measurable F := measurable_interpolatedSample N hd
  have h₀ (s : ℝ) : Integrable (fun p ↦ F (s,p)) ν ∧ (∫ p, F (s,p) ∂ν) = m := by
    let P := poissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw N hd (unitIntervalInteriorLevel s)
      (unitIntervalInteriorLevel_mem s).1 (unitIntervalInteriorLevel_mem s).2
    have hP := integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw N hd
      (unitIntervalInteriorLevel s) (unitIntervalInteriorLevel_mem s).1 (unitIntervalInteriorLevel_mem s).2
    have hs : Measurable (fun p ↦ F (s,p)) := hF.comp (measurable_const.prodMk measurable_id)
    have hMP : MeasurePreserving (fun p ↦ F (s,p)) ν (P : Measure ℝ) :=
      ⟨hs,map_interpolatedSample N hd s⟩
    refine ⟨hMP.integrable_comp_of_integrable hP.1,?_⟩
    have he := integral_map (μ:=ν) hs.aemeasurable (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
    rw [hMP.map_eq] at he
    exact he.symm.trans hP.2
  have hFI : Integrable F μ := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun s ↦ (h₀ s).1,?_⟩
    have he (s : ℝ) : (∫ p, ‖F (s,p)‖ ∂ν) = m := by
      calc
        _ = ∫ p, F (s,p) ∂ν := integral_congr_ae
          (ae_of_all _ fun p ↦ Real.norm_of_nonneg (interpolatedSample_nonneg N hd s p))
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

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, Real.exp (-u*x) ∂(poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw N hd : Measure ℝ)) =
      ∫ s in (0:ℝ)..1, Real.exp (s*poissonSwitchBridgeEnergyOmittedLogLaplace u N+
        (1-s)*poissonSwitchBridgeEnergyGammaQuadratureOmittedLogLaplace u N hd) := by
  let F (p : ℝ × InterpolationSource N hd) := interpolatedSample N hd p.1 p.2
  let E (x : ℝ) := Real.exp (-u*x)
  let ν := interpolationSourceMeasure N hd
  let μ := uniformUnitLevelMeasure.prod ν
  have hF : Measurable F := measurable_interpolatedSample N hd
  have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hI : Integrable (fun p ↦ E (F p)) μ := by
    apply Integrable.of_bound (hE.comp hF).aestronglyMeasurable 1
    exact ae_of_all _ fun p ↦ by
      change ‖E (F p)‖ ≤ 1
      rw [show ‖E (F p)‖ = E (F p) from Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
        (interpolatedSample_nonneg N hd p.1 p.2))
  change (∫ x, E x ∂μ.map F) = _
  rw [integral_map hF.aemeasurable hE.aestronglyMeasurable,integral_prod _ hI]
  rw [intervalIntegral.integral_of_le zero_le_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  change (∫ s, ∫ p, E (F (s,p)) ∂ν ∂uniformUnitLevelMeasure) = _
  apply integral_congr_ae
  filter_upwards [ae_mem_Ioo_uniformUnitLevelMeasure] with s hs
  have hM : Measurable (fun p ↦ F (s,p)) := hF.comp (measurable_const.prodMk measurable_id)
  have hMap : ν.map (fun p ↦ F (s,p)) =
      (poissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw N hd s hs.1 hs.2 : Measure ℝ) := by
    have he : unitIntervalInteriorLevel s = s := unitIntervalInteriorLevel_eq hs
    simpa only [he] using map_interpolatedSample N hd s
  rw [← integral_map hM.aemeasurable hE.aestronglyMeasurable,hMap]
  exact integral_exp_neg_mul_poissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw N hd s hs.1 hs.2 hu

end NHBandPoisson.PlanarPoissonSample
