module

public import NHBandPoisson.CrossoverArcNormalizedBridgeFields
public import NHBandPoisson.CrossoverArcScalarReferenceMeshTests

/-! Removing the positive floor in the limiting normalized mass
recovers the unnormalized bridge response in bounded tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem map_crossoverArcNormalizedBridgePaths (T : ℝ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    (μ.prod μ).map (crossoverArcNormalizedBridgePaths m) =
      (μ.map (unitIntervalNormalizedExponentialPath 1)).prod
        (μ.map (fun f : P ↦ f+crossoverWindingPath m)) := by
  intro μ
  exact (Measure.map_prod_map μ μ
    (continuous_unitIntervalNormalizedExponentialPath 1).measurable
    (continuous_id.add_const (crossoverWindingPath m)).measurable).symm

theorem tendsto_integral_crossoverArcNormalizedBridge_remove_floor (T : ℝ) (r s : ℂ)
    (hrs : r*s≠0) (d : ℝ) (m : ℤ) (ψ : ℂ→ᵇℂ)
    (a : ℕ→ℝ) (ha : ∀ n,0<a n) (ha₀ : Tendsto a atTop (𝓝 0)) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let M := μ.map (unitIntervalNormalizedExponentialPath 1)
    let A := μ.map (fun f : P ↦ f+crossoverWindingPath m)
    Tendsto (fun n ↦ ∫ g,ψ (crossoverArcPathResponse r s d (crossoverArcMassAngleFields (a n) (ha n) g))
      ∂M.prod A) atTop (𝓝 (∫ f,ψ (crossoverArcBridgeResponse r s d m f) ∂μ.prod μ)) := by
  intro μ M A
  let G (n : ℕ) (g : P×P) :=
    ψ (crossoverArcPathResponse r s d (crossoverArcMassAngleFields (a n) (ha n) g))
  let H := crossoverArcNormalizedBridgePaths m
  have hH : Continuous H := continuous_crossoverArcNormalizedBridgePaths m
  have hG (n : ℕ) : Continuous (G n) :=
    ψ.continuous.comp ((continuous_crossoverArcPathResponse r s hrs d).comp
      (continuous_crossoverArcMassAngleFields (a n) (ha n)))
  have hMap (n : ℕ) : (∫ g,G n g ∂M.prod A)=(∫ f,G n (H f) ∂μ.prod μ) := by
    rw [← map_crossoverArcNormalizedBridgePaths T m]
    exact integral_map hH.measurable.aemeasurable (hG n).aestronglyMeasurable
  have hPt (f : P×P) : Tendsto (fun n ↦ G n (H f)) atTop
      (𝓝 (ψ (crossoverArcBridgeResponse r s d m f))) := by
    obtain ⟨b,hb,hMin⟩ := exists_pos_le_crossoverArcNormalizedBridgeMass m f
    have hEventually : (fun n ↦ G n (H f)) =ᶠ[atTop]
        (fun _ ↦ ψ (crossoverArcBridgeResponse r s d m f)) := by
      filter_upwards [ha₀.eventually (Iio_mem_nhds hb)] with n hn
      exact congrArg (fun z ↦ ψ z)
        (crossoverArcPathResponse_normalizedBridge r s hrs d (a n) (ha n) m f
          (fun u ↦ hn.le.trans (hMin u)))
    exact tendsto_const_nhds.congr' hEventually.symm
  have h := tendsto_integral_of_dominated_convergence (μ:=μ.prod μ) (fun _ ↦ ‖ψ‖)
    (fun n ↦ ((hG n).comp hH).aestronglyMeasurable) (integrable_const ‖ψ‖)
    (fun n ↦ Eventually.of_forall fun _ ↦ ψ.norm_coe_le_norm _)
    (Eventually.of_forall hPt)
  change Tendsto (fun n ↦ ∫ g,G n g ∂M.prod A) atTop _
  simpa only [hMap,Function.comp_def] using h

theorem tendsto_crossoverArcNormalizedBridgeWinding_remove_floor {T : ℝ} (hT : 0<T)
    (r s : ℂ) (hrs : r*s≠0) (d : ℝ) (ψ : ℂ→ᵇℂ)
    (a : ℕ→ℝ) (ha : ∀ n,0<a n) (ha₀ : Tendsto a atTop (𝓝 0)) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let M := μ.map (unitIntervalNormalizedExponentialPath 1)
    let A (m : ℤ) := μ.map (fun f : P ↦ f+crossoverWindingPath m)
    Tendsto (fun n ↦ ∑' m : ℤ,(crossoverGaussianWindingWeight T m:ℂ)*((-1:ℂ)^m*
      ∫ g,ψ (crossoverArcPathResponse r s d (crossoverArcMassAngleFields (a n) (ha n) g)) ∂M.prod (A m)))
      atTop (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight T m:ℂ)*((-1:ℂ)^m*
        ∫ f,ψ (crossoverArcBridgeResponse r s d m f) ∂μ.prod μ))) := by
  intro μ M A
  refine tendsto_crossoverGaussianWindingWeightedSum (fun _ ↦ T) hT tendsto_const_nhds
    _ _ ?_ (norm_nonneg ψ) ?_
  · intro m
    exact (tendsto_integral_crossoverArcNormalizedBridge_remove_floor T r s hrs d m ψ a ha ha₀
      ).const_mul ((-1:ℂ)^m)
  · filter_upwards with n m
    rw [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
    let ν : Measure (P×P) := M.prod (A m)
    have hProb : IsProbabilityMeasure ν := by
      dsimp only [ν,M,A,μ]
      rw [← map_crossoverArcNormalizedBridgePaths T m]
      exact (Measure.isProbabilityMeasure_map_iff
        (continuous_crossoverArcNormalizedBridgePaths m).measurable.aemeasurable).mpr inferInstance
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=ν)
      (Eventually.of_forall fun g ↦ ψ.norm_coe_le_norm
        (crossoverArcPathResponse r s d (crossoverArcMassAngleFields (a n) (ha n) g)))

end NHBandPoisson
