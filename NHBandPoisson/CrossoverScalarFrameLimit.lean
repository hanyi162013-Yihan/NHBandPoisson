module

public import NHBandPoisson.CrossoverBrownianBridgeLaw
public import NHBandPoisson.PinnedRingGibbsCriticalBridge
public import NHBandPoisson.RingIncrementPathCell
public import NHBandPoisson.ParameterizedProbabilityMeasureTransform
public import NHBandPoisson.QuadraticRingBrownianBridgeScaling

/-! The centered scalar positive frame action in Section 16 is the
energy-only ring increment law. Its unscaled interpolated path
converges at fixed width ratio to the bridge at the effective time. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)

def crossoverScalarFrameStepEnergy (q p x : ℝ) : ℝ :=
  localEnergy q p x-(1-q)*(x-p)/3

theorem sum_crossoverScalarFrameStepEnergy (q : ℝ) {l : ℕ} (x : Fin l → ℝ) :
    (∑ i, crossoverScalarFrameStepEnergy q (x ((finRotate l).symm i)) (x i))=
      periodicEnergy q x := by
  simp only [crossoverScalarFrameStepEnergy,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,
    Equiv.sum_comp (finRotate l).symm x,sub_self,mul_zero,zero_div,sub_zero]
  rfl

theorem map_quadraticRingBrownianBridgePathLaw_crossoverTime {q : ℝ} (hq : 0≤q) (hq' : q<1)
    {τ : ℝ} (hτ : 0≤τ) :
    (quadraticRingBrownianBridgePathLaw q hq hq').map (fun f : P ↦ Real.sqrt τ • f)=
      crossoverBrownianBridgePathLaw (3*τ/(2*(1-q))) := by
  let d := Real.sqrt (2*(3*τ/(2*(1-q)))/3)
  let c := Real.sqrt τ
  let b (q : ℝ) := quadraticRingBridgeScale q
  have hb : 0<b q := quadraticRingBridgeScale_pos hq'
  have hb₀ : 0<b 0 := quadraticRingBridgeScale_pos zero_lt_one
  have hν := PlanarPoissonSample.poissonSwitchVarianceRate_pos
  have hGap : 1-q≠0 := (sub_pos.mpr hq').ne'
  have hd₂ : d^2=τ/(1-q) := by
    unfold d
    rw [Real.sq_sqrt (by positivity [sub_pos.mpr hq'])]
    field_simp [hGap]
  have hEq : c*b q=d*b 0 := by
    apply (sq_eq_sq₀ (by unfold c; positivity) (by unfold d; positivity)).mp
    apply mul_right_cancel₀ hν.ne'
    rw [mul_pow,mul_pow,Real.sq_sqrt hτ,hd₂,mul_assoc,mul_assoc,
      sq_quadraticRingBridgeScale_mul_varianceRate hq',
      sq_quadraticRingBridgeScale_mul_varianceRate zero_lt_one]
    field_simp [hGap]
    ring
  unfold crossoverBrownianBridgePathLaw
  change (quadraticRingBrownianBridgePathLaw q hq hq').map (fun f : P ↦ c • f)=
    (quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map (fun f : P ↦ d • f)
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge hq hq',
    quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge le_rfl zero_lt_one]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  have hSmul (r : ℝ) : Measurable (fun f : P ↦ r • f) := (continuous_id.const_smul r).measurable
  rw [Measure.map_map (hSmul c) (hSmul (b q)),Measure.map_map (hSmul d) (hSmul (b 0))]
  congr 1
  funext x
  change c • (b q • x)=d • (b 0 • x)
  rw [smul_smul,smul_smul,hEq]

def crossoverScalarFrameLaw (l : ℕ) {q W : ℝ} (hq : 0≤q) (hq' : q≤1) (hW : 0<W) :
    ProbabilityMeasure (RingIncrements (l+1)) :=
  pinnedRingGibbsProbabilityLaw l q W (fun _ ↦ 0)
    (gibbsWeight_lintegral_ne_top l hq hq' hW.le (L:=0) (by positivity)
      measurable_const (fun _ _ ↦ by simp))

set_option maxHeartbeats 7600000 in
theorem tendsto_crossoverScalarFrameLogPathLaw
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n, 0≤q n) (hBulk : ∀ n, q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hl : ∀ n, 2≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0<W n) (hWidth : Tendsto W atTop atTop)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ (crossoverScalarFrameLaw (l n) (hq n) ((hBulk n).trans (by linarith only [hδ])) (hW n)).map
      (ringIncrementPathReadout (l n+1) 1)) atTop
      (𝓝 (crossoverBrownianBridgePathLaw (3*τ/(2*(1-q₀))))) := by
  let A (n : ℕ) := crossoverScalarFrameLaw (l n) (hq n) ((hBulk n).trans (by linarith only [hδ])) (hW n)
  let Q := quadraticRingBrownianBridgePathLaw q₀ hq₀ hq₀'
  let c (n : ℕ) := Real.sqrt ((l n+1:ℝ)/W n)
  let d (n : ℕ) := Real.sqrt (W n/(l n+1:ℝ))
  let R (n : ℕ) := (A n).map (ringIncrementPathReadout (l n+1) (d n))
  have hScale : ∀ᶠ n in atTop, (((l n+1:ℕ):ℝ))/W n≤τ+1 := by
    filter_upwards [hRatio.eventually (Iio_mem_nhds (lt_add_one τ))] with n hn
    exact (by simpa only [Nat.cast_add,Nat.cast_one] using hn.le)
  have hR : Tendsto R atTop (𝓝 Q) := by
    have h := tendsto_pinnedRingGibbsInterpolatedPathLaw_of_boundedWidth_smallPrefactor
      q hq₀ hq₀' hδ hδ' hq hBulk hQL l hl hL W (fun _ ↦ 0) hW hWidth (fun _ ↦ le_rfl)
      (fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ _ ↦ by simp)
      (fun n ↦ gibbsWeight_lintegral_ne_top (l n) (hq n) ((hBulk n).trans (by linarith only [hδ]))
        (hW n).le (L:=0) (div_pos (hW n) (by norm_num)) measurable_const (fun _ _ ↦ by simp))
      hScale (by simp)
    simpa only [R,A,d,Q,crossoverScalarFrameLaw,Nat.cast_add,Nat.cast_one] using h
  have hc : Tendsto c atTop (𝓝 (Real.sqrt τ)) := Real.continuous_sqrt.continuousAt.tendsto.comp hRatio
  have hContinuous := continuous_probabilityMeasure_map_of_joint_continuous
    (T:=fun p : ℝ×P ↦ p.1 • p.2) (continuous_fst.smul continuous_snd)
  have h := hContinuous.continuousAt.tendsto.comp (hc.prodMk_nhds hR)
  have he : (fun n ↦ (R n).map (fun f : P ↦ c n • f)) =
      fun n ↦ (A n).map (ringIncrementPathReadout (l n+1) 1) := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    simp only [R,ProbabilityMeasure.toMeasure_map]
    have hSmul : Measurable (fun f : P ↦ c n • f) := (continuous_id.const_smul (c n)).measurable
    rw [Measure.map_map hSmul (continuous_ringIncrementPathReadout _ _).measurable]
    congr 1
    funext y
    ext t
    change c n*ringIncrementPathReadout (l n+1) (d n) y t=ringIncrementPathReadout (l n+1) 1 y t
    rw [ringIncrementPathReadout_apply,ringIncrementPathReadout_apply,← mul_assoc,one_mul]
    have hcd : c n*d n=1 := by
      unfold c d
      rw [← Real.sqrt_mul (div_nonneg (by positivity) (hW n).le),
        show (l n+1:ℝ)/W n*(W n/(l n+1:ℝ))=1 by field_simp [(hW n).ne'],
        Real.sqrt_one]
    rw [hcd,one_mul]
  change Tendsto (fun n ↦ (R n).map (fun f : P ↦ c n • f)) atTop
    (𝓝 (Q.map (fun f : P ↦ Real.sqrt τ • f))) at h
  rw [he,map_quadraticRingBrownianBridgePathLaw_crossoverTime hq₀ hq₀' hτ] at h
  exact h

end NHBandPoisson
