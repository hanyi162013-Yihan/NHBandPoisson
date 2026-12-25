module

public import NHBandPoisson.CrossoverArcZeroPalmMoment
public import NHBandPoisson.CrossoverContinuumPalmCofactorLocalization
public import NHBandPoisson.NormalizedExponentialMassBounds

/-! A bounded physical location test turns the zero-field spatial
cofactor moment into the known Palm displacement second moment. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local notation "Z" => P × (A × A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverArcPalmLocationTest (f : P) (p : P) : ℝ :=
  min 1 (max 0 (unitIntervalPathMean (f*p)))

theorem continuous_crossoverArcPalmLocationTest (f : P) :
    Continuous (crossoverArcPalmLocationTest f) :=
  continuous_const.min (continuous_const.max
    (unitIntervalPathMean.continuous.comp (continuous_const.mul continuous_id)))

theorem crossoverArcPalmLocationTest_nonneg (f p : P) :
    0≤crossoverArcPalmLocationTest f p := le_min zero_le_one (le_max_left _ _)

theorem crossoverArcPalmLocationTest_le_one (f p : P) :
    crossoverArcPalmLocationTest f p≤1 := min_le_left _ _

theorem crossoverArcPalmLocationTest_eq_mean {f p : P}
    (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) (hp : ∀ t,0≤p t)
    (hMean : unitIntervalPathMean p=1) :
    crossoverArcPalmLocationTest f p=unitIntervalPathMean (f*p) := by
  have h₀ : 0≤unitIntervalPathMean (f*p) := by
    rw [← unitIntervalPathMean.map_zero]
    exact unitIntervalPathMean_mono (fun t ↦ by
      simp only [ContinuousMap.zero_apply,ContinuousMap.mul_apply]
      exact mul_nonneg (hf t) (hp t))
  have h₁ : unitIntervalPathMean (f*p)≤1 := by
    rw [← hMean]
    exact unitIntervalPathMean_mono (fun t ↦ by
      simp only [ContinuousMap.mul_apply]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf₁ t) (hp t))
  simp only [crossoverArcPalmLocationTest,max_eq_right h₀,min_eq_right h₁]

theorem add_crossoverArcPalmLocationTest_compl (f p : P)
    (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) (hp : ∀ t,0≤p t) (hMean : unitIntervalPathMean p=1) :
    crossoverArcPalmLocationTest f p+crossoverArcPalmLocationTest (1-f) p=1 := by
  have h₀ (t : unitInterval) : 0≤(1-f) t := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,sub_nonneg]
    exact hf₁ t
  have h₁ (t : unitInterval) : (1-f) t≤1 := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,sub_le_self_iff]
    exact hf t
  rw [crossoverArcPalmLocationTest_eq_mean hf hf₁ hp hMean,
    crossoverArcPalmLocationTest_eq_mean h₀ h₁ hp hMean,← map_add,← add_mul]
  simpa only [add_sub_cancel,add_sub_cancel_left,one_mul] using hMean

def crossoverArcPalmCircleMark (d : ℝ) (x : A) : ℂ :=
  crossoverArcIntervalMark d (crossoverRankOneMarkTime x)

theorem ofReal_integral_crossoverArcPalmLocationTest_eq_location
    (T : ℝ≥0) (hT : 0<T) (b : A→ℂ) (hb : Measurable b) (hb₁ : ∀ t,‖b t‖≤1)
    (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) :
    ENNReal.ofReal ((∫ z : Z, (‖b z.2.1‖^2:ℝ)*
      (crossoverArcPalmLocationTest f (crossoverRankOnePalmProfile T z):ℂ)
      ∂((crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverRankOneMarkLaw T))).re) =
      ∫⁻ x : A,ENNReal.ofReal (f (crossoverRankOneMarkTimeIco x))*
        crossoverContinuumCofactorSecondMoment T b x ∂H := by
  let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverRankOneMarkLaw T)
  let : IsProbabilityMeasure (crossoverRankOneMarkLaw T) := isProbabilityMeasure_crossoverRankOneMarkLaw hT
  let F (x : A) := f (crossoverRankOneMarkTimeIco x)
  let D (z : Z×A) := crossoverCirclePalmNormalizedDensity T z.1.1 z.1.2.1 z.1.2.2 z.2
  let V (z : Z) := crossoverRankOnePalmProfile T z
  let χ := crossoverArcPalmLocationTest f
  let U (z : Z) := (‖b z.2.1‖^2:ℝ)*(χ (V z):ℂ)
  let G (z : Z×A) := ENNReal.ofReal (‖b z.1.2.1‖^2)*ENNReal.ofReal (F z.2)
  have hF : Measurable F := f.continuous.measurable.comp measurable_crossoverRankOneMarkTimeIco
  have hD : Measurable D := measurable_crossoverCirclePalmNormalizedDensity T
  have hD₀ (z : Z×A) : 0≤D z := (crossoverCirclePalmNormalizedDensity_pos T _ _ _ _).le
  have hG : Measurable G := ((hb.comp measurable_fst.snd.fst).norm.pow_const 2).ennreal_ofReal.mul
    (hF.comp measurable_snd).ennreal_ofReal
  have hχ := continuous_crossoverArcPalmLocationTest f
  have hχM (p : P) : ‖(χ p:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (crossoverArcPalmLocationTest_nonneg f p)]
    exact crossoverArcPalmLocationTest_le_one f p
  have hB (x : A) : ‖((‖b x‖^2:ℝ):ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb₁ x) 2).trans_eq (one_pow _)
  have hU : Measurable U :=
    (Complex.continuous_ofReal.measurable.comp ((hb.comp measurable_snd.fst).norm.pow_const 2)).mul
      ((Complex.continuous_ofReal.measurable.comp hχ.measurable).comp
        (measurable_crossoverRankOnePalmProfile T))
  have hUI : Integrable U μ := (integrable_const 1).mono' hU.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      change ‖((‖b z.2.1‖^2:ℝ):ℂ)*(χ (V z):ℂ)‖≤1
      rw [norm_mul]
      exact (mul_le_mul (hB _) (hχM _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hRe (z : Z) : (U z).re=‖b z.2.1‖^2*χ (V z) := by
    simp only [U,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hR : (∫ p : Z, U p ∂μ).re = ∫ p : Z,(U p).re ∂μ := (integral_re hUI).symm
  have hVal (z : Z) : χ (V z) = ∫ x : A,D (z,x)*F x ∂H := by
    have hp (x : unitInterval) : 0≤V z x :=
      (unitIntervalNormalizedExponentialPath_pos 1 _ x).le
    have hn : unitIntervalPathMean (V z)=1 :=
      unitIntervalPathMean_normalizedExponentialPath 1 _
    change crossoverArcPalmLocationTest f (V z) = _
    rw [crossoverArcPalmLocationTest_eq_mean hf hf₁ hp hn,
      unitIntervalPathMean_eq_integral_crossoverRankOneMarkTimeIco]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change (f * V z) (crossoverRankOneMarkTimeIco x) = D (z,x)*F x
      unfold D
      rw [crossoverCirclePalmNormalizedDensity_eq_profile,ContinuousMap.mul_apply]
      exact mul_comm _ _
  have hDensity (z : Z) : (∫⁻ x : A, ENNReal.ofReal (D (z,x))*ENNReal.ofReal (F x) ∂H) =
      ENNReal.ofReal (χ (V z)) := by
    rw [hVal]
    have hi : Integrable (fun x : A ↦ D (z,x)*F x) H :=
      (integrable_crossoverCirclePalmNormalizedDensity T z.1 z.2.1 z.2.2).mono'
        (((hD.comp (measurable_const.prodMk measurable_id)).mul hF).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hD₀ _) (hf _))]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf₁ _) (hD₀ (z,x)))
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ mul_nonneg (hD₀ _) (hf _))]
    exact lintegral_congr (fun x ↦ (ENNReal.ofReal_mul (hD₀ (z,x))).symm)
  have hWeighted :
      (∫⁻ z : Z,ENNReal.ofReal (‖b z.2.1‖^2*χ (V z)) ∂μ) =
        ∫⁻ z : Z×A,G z ∂crossoverContinuumPalmSamplingLaw T := by
    unfold crossoverContinuumPalmSamplingLaw
    rw [lintegral_withDensity_eq_lintegral_mul _ hD.ennreal_ofReal hG,
      lintegral_prod _ (hD.ennreal_ofReal.mul hG).aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    change _ = ∫⁻ x : A,ENNReal.ofReal (D (z,x))*
      (ENNReal.ofReal (‖b z.2.1‖^2)*ENNReal.ofReal (F x)) ∂H
    simp_rw [← mul_assoc,mul_comm (ENNReal.ofReal (D _)) (ENNReal.ofReal (‖b z.2.1‖^2)),mul_assoc]
    have hMeas : Measurable (fun x ↦ ENNReal.ofReal (D (z,x))*ENNReal.ofReal (F x)) :=
      (hD.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul hF.ennreal_ofReal
    rw [lintegral_const_mul _ hMeas,hDensity]
  have hDisplacement :
      (∫⁻ z : Z×A,G z ∂crossoverContinuumPalmSamplingLaw T) =
        ∫⁻ x : A,ENNReal.ofReal (F x)*crossoverContinuumCofactorSecondMoment T b x ∂H := by
    let Q (v : A×A) := ENNReal.ofReal (F v.1)*ENNReal.ofReal (‖b (v.1-v.2)‖^2)
    have hQ : Measurable Q := (hF.comp measurable_fst).ennreal_ofReal.mul
      (((hb.comp (measurable_fst.sub measurable_snd)).norm.pow_const 2).ennreal_ofReal)
    let L (z : Z×A) := (z.2,z.2-z.1.2.1)
    have hL : Measurable L := measurable_snd.prodMk (measurable_snd.sub measurable_fst.snd.fst)
    have hPoint (z : Z×A) : G z=Q (L z) := by
      change ENNReal.ofReal (‖b z.1.2.1‖^2)*ENNReal.ofReal (F z.2)=
        ENNReal.ofReal (F z.2)*ENNReal.ofReal (‖b (z.2-(z.2-z.1.2.1))‖^2)
      rw [show z.2-(z.2-z.1.2.1)=z.1.2.1 by abel,mul_comm]
    simp_rw [hPoint,← lintegral_map hQ hL]
    change (∫⁻ v,Q v ∂(crossoverContinuumPalmSamplingLaw T).map
      (fun z : Z×A ↦ (z.2,z.2-z.1.2.1)))=_
    let : IsProbabilityMeasure (crossoverContinuumPalmDisplacementLaw T) :=
      isProbabilityMeasure_crossoverContinuumPalmDisplacementLaw hT
    rw [map_crossoverContinuumPalmSamplingLaw_location_displacement,lintegral_prod _ hQ.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hMeas : Measurable (fun y : A ↦ ENNReal.ofReal (‖b (x-y)‖^2)) :=
      ((hb.comp (measurable_const.sub measurable_id)).norm.pow_const 2).ennreal_ofReal
    change (∫⁻ y : A,ENNReal.ofReal (F x)*ENNReal.ofReal (‖b (x-y)‖^2)
      ∂crossoverContinuumPalmDisplacementLaw T)=ENNReal.ofReal (F x)*
        (∫⁻ y : A,ENNReal.ofReal (‖b (x-y)‖^2) ∂crossoverContinuumPalmDisplacementLaw T)
    exact lintegral_const_mul (ENNReal.ofReal (F x)) hMeas
  have hReI : Integrable (fun z ↦ (U z).re) μ := Complex.reCLM.integrable_comp hUI
  have hNonneg : ∀ᵐ z ∂μ, 0≤(U z).re := ae_of_all _ fun z ↦ by
    rw [hRe]
    exact mul_nonneg (sq_nonneg _) (crossoverArcPalmLocationTest_nonneg _ _)
  change ENNReal.ofReal ((∫ z,U z ∂μ).re)=_
  rw [hR,ofReal_integral_eq_lintegral_ofReal hReI hNonneg]
  simp_rw [hRe]
  exact hWeighted.trans hDisplacement

theorem ofReal_crossoverArcContinuumPathTestMoment_zero_re_eq_location
    (T : ℝ≥0) (hT : 0<T) (d : ℝ) (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) :
    ENNReal.ofReal ((crossoverArcContinuumPathTestMoment T d 0
      (fun p ↦ (crossoverArcPalmLocationTest f (unitIntervalNormalizedExponentialPath 1 p):ℂ))).re) =
      ∫⁻ x : A,ENNReal.ofReal (f (crossoverRankOneMarkTimeIco x))*
        crossoverContinuumCofactorSecondMoment T (crossoverArcPalmCircleMark d) x ∂H := by
  let χ := crossoverArcPalmLocationTest f
  let b := crossoverArcPalmCircleMark d
  have hχM (p : P) : ‖(χ p:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (crossoverArcPalmLocationTest_nonneg f p)]
    exact crossoverArcPalmLocationTest_le_one f p
  have hb : Measurable b := (measurable_crossoverArcIntervalMark d).comp
    (measurable_subtype_coe.comp measurable_crossoverRankOneMarkTime)
  have hb₁ (t : A) : ‖b t‖≤1 := norm_crossoverArcIntervalMark_le_one d _
  have hPoint (t : A) : b t=((‖b t‖^2:ℝ):ℂ) := by
    unfold b crossoverArcPalmCircleMark crossoverArcIntervalMark
    by_cases h : (crossoverRankOneMarkTime t:ℝ)∈Set.Icc 0 d <;> simp [h]
  rw [crossoverArcContinuumPathTestMoment_zero_eq_palm T hT d (fun p ↦ (χ p:ℂ))
    (Complex.continuous_ofReal.measurable.comp (continuous_crossoverArcPalmLocationTest f).measurable)
    zero_le_one hχM]
  have hIntegral :
      (∫ z : Z, b z.2.1*(χ (crossoverRankOnePalmProfile T z):ℂ)
        ∂((crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverRankOneMarkLaw T))) =
      ∫ z : Z, (‖b z.2.1‖^2:ℝ)*(χ (crossoverRankOnePalmProfile T z):ℂ)
        ∂((crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverRankOneMarkLaw T)) :=
    integral_congr_ae (ae_of_all _ fun z ↦ congrArg (fun c : ℂ ↦ c*(χ (crossoverRankOnePalmProfile T z):ℂ))
      (hPoint z.2.1))
  change ENNReal.ofReal ((∫ z : Z, b z.2.1*(χ (crossoverRankOnePalmProfile T z):ℂ)
    ∂((crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverRankOneMarkLaw T))).re) = _
  rw [hIntegral]
  exact ofReal_integral_crossoverArcPalmLocationTest_eq_location T hT b hb hb₁ f hf hf₁

theorem ofReal_crossoverArcZeroMarkedWindingMoment_re_eq_location
    (T : ℝ≥0) (hT : 0<T) (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) :
    ENNReal.ofReal ((crossoverArcZeroMarkedWindingMoment T g
      (fun p ↦ (crossoverArcPalmLocationTest f (unitIntervalNormalizedExponentialPath 1 p):ℂ))).re) =
      ∫⁻ x : A,ENNReal.ofReal (f (crossoverRankOneMarkTimeIco x))*
        crossoverContinuumCofactorSecondMoment T (fun t : A ↦ g (crossoverRankOneMarkTime t)) x ∂H := by
  let χ := crossoverArcPalmLocationTest f
  let b (t : A) := g (crossoverRankOneMarkTime t)
  have hχM (p : P) : ‖(χ p:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (crossoverArcPalmLocationTest_nonneg f p)]
    exact crossoverArcPalmLocationTest_le_one f p
  have hb : Measurable b :=
    hg.comp (measurable_subtype_coe.comp measurable_crossoverRankOneMarkTime)
  rw [crossoverArcZeroMarkedWindingMoment_eq_palm T hT g hg hg₁ (fun p ↦ (χ p:ℂ))
    (Complex.continuous_ofReal.measurable.comp (continuous_crossoverArcPalmLocationTest f).measurable)
    zero_le_one hχM]
  exact ofReal_integral_crossoverArcPalmLocationTest_eq_location T hT b hb (fun _ ↦ hg₁ _) f hf hf₁

end NHBandPoisson
