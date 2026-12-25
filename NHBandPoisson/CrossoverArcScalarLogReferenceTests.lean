module

public import NHBandPoisson.CrossoverArcLogAngleFields
public import NHBandPoisson.CrossoverArcCouplingWeakTests
public import NHBandPoisson.CrossoverScalarReferenceWindingLimit

/-! Testing the ideal mesh against the raw scalar log reference law
gives the Brownian bridge winding limit without a mass floor. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

set_option maxHeartbeats 3500000 in
theorem tendsto_crossoverArcScalarLogReferenceMeshTests
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hl : ∀ n,2≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {r s : ℂ} (hrs : r*s≠0) {u v : ℕ→ℂ} (hu : Tendsto u atTop (𝓝 r)) (hv : Tendsto v atTop (𝓝 s))
    (d : ℝ) (ψ : ℂ→ᵇℂ) :
    let T n := 3*((l n+1:ℝ)/W n)/(2*(1-q n))
    let T₀ := 3*τ/(2*(1-q₀))
    let M n := (crossoverScalarFrameLaw (l n) (hq n) ((hBulk n).trans (by linarith only [hδ]))
      (hW n)).map (ringIncrementPathReadout (l n+1) 1)
    let A n m := (quadraticRingInterpolatedPathLaw (q n) (W n) (l n+1)).map
      (fun g : P ↦ Real.sqrt ((l n+1:ℝ)/W n) • g+crossoverWindingPath m)
    let μ := (crossoverBrownianBridgePathLaw T₀ : Measure P)
    Tendsto (fun n ↦ ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*
      ((-1:ℂ)^m*∫ g,ψ (crossoverArcSampledPathBorder (u n) (v n) d (crossoverArcLogAngleFields g) (l n))
        ∂((M n).prod (A n m) : Measure (P×P)))) atTop
      (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight T₀ m:ℂ)*((-1:ℂ)^m*
        ∫ f,ψ (crossoverArcBridgeResponse r s d m f) ∂μ.prod μ))) := by
  intro T T₀ M A μ
  let μ₀ := crossoverBrownianBridgePathLaw T₀
  let A₀ (m : ℤ) := μ₀.map (fun g : P ↦ g+crossoverWindingPath m)
  have hT₀ : 0<T₀ := by unfold T₀; positivity [sub_pos.mpr hq₀']
  have hT : Tendsto T atTop (𝓝 T₀) := by
    unfold T T₀
    exact (hRatio.const_mul 3).div ((tendsto_const_nhds.sub hQL).const_mul 2)
      (mul_ne_zero (by norm_num) (sub_pos.mpr hq₀').ne')
  have hM : Tendsto M atTop (𝓝 μ₀) :=
    tendsto_crossoverScalarFrameLogPathLaw q hq₀ hq₀' hδ hδ' hq hBulk hQL
      l hl hL W hW hWidth hτ.le hRatio
  have hA (m : ℤ) : Tendsto (fun n ↦ A n m) atTop (𝓝 (A₀ m)) :=
    tendsto_crossoverGaussianWindingPathLaw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio m
  refine tendsto_crossoverGaussianWindingWeightedSum T hT₀ hT _ _ ?_ (norm_nonneg ψ) ?_
  · intro m
    have hPair := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hM.prodMk_nhds (hA m))
    let k (x : P×P) := ψ (crossoverArcPathResponse r s d (crossoverArcLogAngleFields x))
    have hk : Continuous k := ψ.continuous.comp
      ((continuous_crossoverArcPathResponse r s hrs d).comp continuous_crossoverArcLogAngleFields)
    let D (x : P×P) := (x.1,x.2+crossoverWindingPath m)
    have hD : Continuous D := continuous_fst.prodMk (continuous_snd.add_const _)
    have hPush : ((μ₀.prod (A₀ m) : ProbabilityMeasure (P×P)) : Measure (P×P))=(μ.prod μ).map D := by
      change μ.prod (μ.map (fun g : P ↦ g+crossoverWindingPath m))=(μ.prod μ).map D
      have h := Measure.map_prod_map μ μ (f:=id) (g:=fun x : P ↦ x+crossoverWindingPath m)
        measurable_id (continuous_id.add_const _).measurable
      rwa [Measure.map_id] at h
    have hInt : (∫ g,k g ∂(μ₀.prod (A₀ m) : Measure (P×P)))=
        (∫ f,ψ (crossoverArcBridgeResponse r s d m f) ∂μ.prod μ) := by
      rw [hPush,integral_map hD.measurable.aemeasurable hk.aestronglyMeasurable]
      congr 1
      funext f
      exact congrArg (fun z ↦ ψ z) (crossoverArcPathResponse_logBridge r s d m f)
    have hLimit := tendsto_integral_crossoverArcSampledPathBorder_varyingCoupling_test hrs hu hv d l hL
      hPair crossoverArcLogAngleFields continuous_crossoverArcLogAngleFields ψ
    change Tendsto _ atTop (𝓝 (∫ f,k f ∂(μ₀.prod (A₀ m) : Measure (P×P)))) at hLimit
    rw [hInt] at hLimit
    exact hLimit.const_mul ((-1:ℂ)^m)
  · filter_upwards with n m
    rw [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=((M n).prod (A n m) : Measure (P×P)))
        (Eventually.of_forall fun g ↦ ψ.norm_coe_le_norm
          (crossoverArcSampledPathBorder (u n) (v n) d (crossoverArcLogAngleFields g) (l n))))

end NHBandPoisson
