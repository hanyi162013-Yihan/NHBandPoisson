module

public import NHBandPoisson.CenteredGaussianSmallBall
public import NHBandPoisson.RingBlockMassToleranceLimit

/-! The centered bridge norm gives positive mass to every open
interval of positive radii. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace NHBandPoisson

open PlanarPoissonSample

def quadraticRingCenteredBridgeMidpointDirection (q : ℝ) : C(unitInterval, ℝ) :=
  quadraticRingBridgeScale q • unitIntervalCenteredPath unitIntervalBridgeMidpointTent

theorem norm_quadraticRingCenteredBridgeMidpointDirection_pos {q : ℝ} (hq' : q < 1) :
    0 < ‖quadraticRingCenteredBridgeMidpointDirection q‖ := by
  apply norm_pos_iff.mpr
  intro h
  let c := quadraticRingBridgeScale q
  let M := unitIntervalPathMean unitIntervalBridgeMidpointTent
  have hc := (quadraticRingBridgeScale_pos hq').ne'
  have hEval (t : unitInterval) : c * (unitIntervalBridgeMidpointTent t - M) = 0 := by
    have he := congrArg (fun f : C(unitInterval, ℝ) ↦ f t) h
    simpa only [quadraticRingCenteredBridgeMidpointDirection, ContinuousMap.smul_apply, smul_eq_mul,
      unitIntervalCenteredPath_apply, ContinuousMap.zero_apply] using he
  have h₀ : unitIntervalBridgeMidpointTent (0 : unitInterval) = 0 := by
    norm_num [unitIntervalBridgeMidpointTent_apply]
  have h₁ : unitIntervalBridgeMidpointTent unitIntervalBridgeMidpoint = 1 := by
    norm_num [unitIntervalBridgeMidpointTent_apply, coe_unitIntervalBridgeMidpoint]
  have he₀ := sub_eq_zero.mp ((mul_eq_zero.mp (hEval 0)).resolve_left hc)
  have he₁ := sub_eq_zero.mp ((mul_eq_zero.mp (hEval unitIntervalBridgeMidpoint)).resolve_left hc)
  rw [h₀] at he₀
  rw [h₁] at he₁
  exact zero_ne_one (he₀.trans he₁.symm)

set_option maxHeartbeats 4200000 in
theorem measure_quadraticRingCenteredBridge_ball_midpointDirection_pos {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ))
      (ball (a • quadraticRingCenteredBridgeMidpointDirection q) r) := by
  let X := C(unitInterval, ℝ)
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure X)
  let c := quadraticRingBridgeScale q
  let S := c • unitIntervalCenteredPath
  let g := S unitIntervalBridgeMidpointTent
  let R : X →L[ℝ] X := ContinuousLinearMap.id ℝ X -
    (ContinuousMap.evalCLM ℝ unitIntervalBridgeMidpoint).smulRight unitIntervalBridgeMidpointTent
  let B := S.comp R
  let Q := μ.map B
  let U (f : X) := f unitIntervalBridgeMidpoint
  let v := (poissonSwitchVarianceRate / 4).toNNReal
  let G := gaussianReal 0 v
  let P (f : X) := (U f, B f)
  let K (p : ℝ × X) := p.2 + p.1 • g
  let : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  let : IsGaussian Q := ((IsGaussian.hasGaussianLaw_id (μ := μ)).map B).isGaussian_map
  have hU : Measurable U := ContinuousMap.measurable_eval _
  have hS : Measurable S := S.continuous.measurable
  have hB : Measurable B := B.continuous.measurable
  have hK : Measurable K := (continuous_snd.add (continuous_fst.smul continuous_const)).measurable
  have hR (f : X) : R f = unitIntervalBridgeMidpointResidual f := rfl
  have hInd : IndepFun U B μ := by
    have h := indepFun_poissonSwitchBrownianBridgeMidpoint_residual.comp measurable_id hS
    exact h
  have hm : μ.map U = G := poissonSwitchBrownianBridgePathLaw_map_midpoint
  have hProd : μ.map P = G.prod Q := by
    rw [← hm]
    exact hInd.map_prod_eq_prod_map_map hU.aemeasurable hB.aemeasurable
  have hMean (T : StrongDual ℝ X) : ∫ f, T f ∂Q = 0 := by
    rw [integral_map hB.aemeasurable T.continuous.measurable.aestronglyMeasurable]
    exact integral_bridge_continuousLinearMap_zero (T.comp B)
  have hSplit (f : X) : K (P f) = S f := by
    change S (R f) + U f • S unitIntervalBridgeMidpointTent = S f
    rw [← S.map_smul, ← S.map_add, hR]
    exact congrArg S (unitIntervalBridgeMidpointResidual_add f)
  have hRing : (quadraticRingCenteredBridgeLaw q hq hq' : Measure X) = (G.prod Q).map K := by
    rw [← hProd, Measure.map_map hK (hU.prodMk hB)]
    have he : K ∘ P = S := funext hSplit
    rw [he]
    exact toMeasure_quadraticRingCenteredBridgeLaw_eq hq hq'
  have hv : v ≠ 0 :=
    (Real.toNNReal_pos.mpr (div_pos poissonSwitchVarianceRate_pos (by norm_num))).ne'
  rw [hRing]
  exact measure_ball_smul_pos_of_centeredGaussian_add_gaussianReal Q hMean 0 hv g a hr

theorem measure_quadraticRingCenteredBridgeNormLaw_Ioo_pos {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ) (Ioo a b) := by
  let g := quadraticRingCenteredBridgeMidpointDirection q
  let t := ((a + b) / 2) / ‖g‖
  let r := (b - a) / 4
  have hg : 0 < ‖g‖ := norm_quadraticRingCenteredBridgeMidpointDirection_pos hq'
  have ht : 0 ≤ t := div_nonneg (by linarith) hg.le
  have hr : 0 < r := by dsimp only [r]; linarith
  have hn : ‖t • g‖ = (a + b) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hg.ne'
  have hSub : ball (t • g) r ⊆ (norm : C(unitInterval, ℝ) → ℝ) ⁻¹' Ioo a b := by
    intro f hf
    have hDist : |‖f‖ - (a + b) / 2| < r := by
      rw [← hn]
      apply (abs_norm_sub_norm_le f _).trans_lt
      rwa [← dist_eq_norm]
    have hBounds := abs_lt.mp hDist
    change a < ‖f‖ ∧ ‖f‖ < b
    dsimp only [r] at hBounds
    constructor <;> linarith
  change 0 < ((quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).map norm) (Ioo a b)
  rw [Measure.map_apply continuous_norm.measurable measurableSet_Ioo]
  exact (measure_quadraticRingCenteredBridge_ball_midpointDirection_pos hq hq' t hr).trans_le
    (measure_mono hSub)

theorem strictMonoOn_cdf_quadraticRingCenteredBridgeNormLaw {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    StrictMonoOn (cdf (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ)) (Ici 0) := by
  intro a ha b _ hab
  let μ := (quadraticRingCenteredBridgeNormLaw q hq hq' : Measure ℝ)
  have hPos := measure_quadraticRingCenteredBridgeNormLaw_Ioo_pos hq hq' ha hab
  have hReal : 0 < μ.real (Ioo a b) := ENNReal.toReal_pos hPos.ne' (measure_ne_top _ _)
  have hDis : Disjoint (Iic a) (Ioo a b) := by
    rw [disjoint_left]
    exact fun x hx hx' ↦ not_lt_of_ge hx hx'.1
  have hSub : Iic a ∪ Ioo a b ⊆ Iic b := fun x hx ↦
    hx.elim (fun hx' ↦ hx'.trans hab.le) (fun hx' ↦ hx'.2.le)
  have hAdd := (measureReal_union (μ := μ) hDis measurableSet_Ioo).symm.trans_le (measureReal_mono hSub)
  change cdf μ a < cdf μ b
  rw [cdf_eq_real, cdf_eq_real]
  linarith only [hReal, hAdd]

end NHBandPoisson

