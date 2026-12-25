module

public import NHBandPoisson.UniformGridBridgeVariation
public import NHBandPoisson.CriticalRingExpectedQuadraticVariation

/-! The exact mass quadratic variation holds along sparse regular
grids. Its expectation therefore converges through all grid lengths. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem ae_tendsto_massUniformGridVariation_exact_of_absolutelyContinuous
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (a : ℝ)
    (R : Measure C(unitInterval, ℝ))
    (hAC : R ≪ ((quadraticRingBrownianBridgePathLaw q hq hq').map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)))
    (N : ℕ → ℕ) (hN : ∀ m, 2^m ≤ N m) :
    ∀ᵐ f ∂R, Tendsto (fun m ↦ unitUniformGridVariation (N m) f) atTop
      (𝓝 ((a^2/(2*(1-q)/3))*unitIntervalPathMean (f^2))) := by
  let G := unitIntervalNormalizedExponentialPath a
  let v := 1/(2*(1-q)/3)
  let L (f : C(unitInterval, ℝ)) := (a^2/(2*(1-q)/3))*unitIntervalPathMean (f^2)
  have hL : Continuous L := (unitIntervalPathMean.continuous.comp (continuous_id.pow 2)).const_mul _
  let D : Set C(unitInterval, ℝ) := {f | Tendsto (fun m ↦ unitUniformGridVariation (N m) f-L f) atTop (𝓝 0)}
  have hD : MeasurableSet D := measurableSet_tendsto _ fun m ↦
    ((continuous_unitUniformGridVariation (N m)).sub hL).measurable
  have hLen : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have hMesh : ∀ η > (0:ℝ), ∀ᶠ m in atTop, ∀ i : Fin (N m),
      dist (unitUniformGrid (N m) i.succ) (unitUniformGrid (N m) i.castSucc) < η := by
    intro η hη
    have ht : Tendsto (fun m ↦ ((N m:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hLen)
    filter_upwards [ht.eventually (Iio_mem_nhds hη)] with m hm i
    rwa [dist_unitUniformGrid_adjacent]
  have hRef : ∀ᵐ f ∂R, f ∈ D := by
    apply hAC.ae_le
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (continuous_unitIntervalNormalizedExponentialPath a).measurable.aemeasurable hD).mpr
    filter_upwards [ae_tendsto_quadraticRingBridge_all_weightedUniformGridVariation hq hq' N hN] with f hw
    have hQ : Tendsto (fun m ↦ pathGridVariation (unitUniformGrid (N m)) f) atTop (𝓝 v) := by
      change Tendsto (fun m ↦ unitUniformGridVariation (N m) f) atTop (𝓝 v)
      simpa only [v,unitUniformGridVariation_eq_weighted_one,unitIntervalPathMean_one,mul_one] using hw 1
    have hErr := tendsto_massGridVariation_sub_weightedLog_zero
      (fun m ↦ unitUniformGrid (N m)) hMesh a f hQ
    have h := hErr.add ((hw ((G f)^2)).const_mul (a^2))
    have he : a^2*(v*unitIntervalPathMean ((G f)^2)) = L (G f) := by dsimp [L,v]; ring
    rw [he] at h
    have hV : Tendsto (fun m ↦ unitUniformGridVariation (N m) (G f)) atTop (𝓝 (L (G f))) := by
      simpa only [G,unitUniformGridVariation,unitUniformGridWeightedVariation,unitUniformGridIncrements,
        pathGridVariation,pathGridWeightedVariation,pathGridIncrements,sub_add_cancel,zero_add] using h
    change Tendsto (fun m ↦ unitUniformGridVariation (N m) (G f)-L (G f)) atTop (𝓝 0)
    simpa only [sub_self] using hV.sub (tendsto_const_nhds (x := L (G f)))
  filter_upwards [hRef] with f hf
  change Tendsto (fun m ↦ unitUniformGridVariation (N m) f-L f) atTop (𝓝 0) at hf
  simpa only [sub_add_cancel,zero_add] using hf.add (tendsto_const_nhds (x := L f))

theorem tendsto_integral_unitUniformGridVariation_exact
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E)) :
    let μ := (R : Measure C(unitInterval, ℝ))
    Tendsto (fun N ↦ ∫ f, unitUniformGridVariation N f ∂μ) atTop
      (𝓝 ((3*a^2/2)*(∫ f, unitIntervalPathMean (f^2) ∂μ))) := by
  intro μ
  obtain ⟨B,_,hB⟩ := exists_uniform_integral_pathGridVariation_sq_le ha hC R hComp
  let G (f : C(unitInterval, ℝ)) := (3*a^2/2)*unitIntervalPathMean (f^2)
  have hG : Continuous G := (unitIntervalPathMean.continuous.comp (continuous_id.pow 2)).const_mul _
  have hG₀ (f : C(unitInterval, ℝ)) : 0 ≤ G f := by
    have h := unitIntervalPathMean_mono (f := 0) (g := f^2) (fun t ↦ sq_nonneg (f t))
    rw [map_zero] at h
    exact mul_nonneg (by positivity) h
  have hGInt : Integrable G μ := by
    simpa only [G,pow_one,unitIntervalMassStatistics] using
      (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 1).2.1.const_mul (3*a^2/2)
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  have hSel (m : ℕ) : ∃ j, 2^m ≤ φ j :=
    (hφ.eventually (eventually_ge_atTop (2^m))).exists
  choose ψ hψ using hSel
  let N := φ ∘ ψ
  let F (m : ℕ) := unitUniformGridVariation (N m)
  have hF (m : ℕ) : Continuous (F m) := continuous_unitUniformGridVariation _
  have hF₀ (m : ℕ) (f : C(unitInterval, ℝ)) : 0 ≤ F m f :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSq (m : ℕ) : Integrable (fun f ↦ (F m f)^2) μ ∧ (∫ f, (F m f)^2 ∂μ) ≤ B :=
    hB (N m) ((pow_pos (by decide : 0 < (2:ℕ)) m).trans_le (hψ m))
      (unitUniformGrid (N m)) (dist_unitUniformGrid_adjacent (N m))
  have hI (m : ℕ) : Integrable (F m) μ :=
    ((memLp_two_iff_integrable_sq (hF m).aestronglyMeasurable).mpr (hSq m).1).integrable (by norm_num)
  have hT : ∀ᵐ f ∂μ, Tendsto (fun m ↦ F m f) atTop (𝓝 (G f)) := by
    have h := ae_tendsto_massUniformGridVariation_exact_of_absolutelyContinuous
      le_rfl zero_lt_one a μ (absolutelyContinuous_of_measureReal_le_sqrt hComp) N hψ
    simpa only [F,G,sub_zero,mul_one,show a^2/(2/3) = 3*a^2/2 by ring] using h
  refine ⟨ψ,?_⟩
  have h := tendsto_integral_of_ae_tendsto_of_uniform_square_bound μ
    (fun m ↦ (hF m).measurable) hG.measurable hF₀ hG₀ hI hGInt hT hSq
  simpa only [F,N,Function.comp_apply,G,integral_const_mul] using h

end NHBandPoisson
