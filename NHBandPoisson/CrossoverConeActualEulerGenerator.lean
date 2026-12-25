module

public import NHBandPoisson.CrossoverConeActualEulerDiagonal
public import NHBandPoisson.CrossoverConeActualEulerMoments
public import NHBandPoisson.CrossoverConeActualEulerUniformMoments
public import NHBandPoisson.CrossoverConeActualEulerShearMean

/-! For the actual free cone transition, a local bound on the fourth
moment of the normalized increment suffices to identify its radial generator. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "V[" k "]" => Fin k → ℝ

theorem exists_crossoverConeActualStep_radial_generator_of_normalized_fourth
    (k : ℕ) (f : V[k+1] → ℝ) {x : V[k+1]} (hx : StrictMono x) (hf : ContDiffAt ℝ 3 f x)
    {B : ℝ}
    (hFourth : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      MemLp (id : E[k+1] → E[k+1]) 4 (crossoverFreeWeylNormalizedEulerCoordinateLaw T k) ∧
      (∫ u : E[k+1], ‖u‖ ^ 4 ∂(crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])) ≤ B) :
    ∃ G : E[k+1] → ℝ, ContDiff ℝ 3 G ∧ HasCompactSupport G ∧
      G =ᶠ[𝓝 0] crossoverConeSpectralEulerTest f x ∧
      Tendsto (fun T ↦ ((∫ u, G u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) - G 0) / T)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * crossoverConeRadialLaplacian f x)) := by
  apply exists_crossoverConeActualStep_radial_generator_of_moments k f hx hf
  · filter_upwards [hFourth] with T ⟨hM,_⟩
    let S : E[k+1] →L[ℝ] E[k+1] := Real.sqrt T • ContinuousLinearMap.id ℝ E[k+1]
    let ν := (crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])
    have hMS : MemLp (id : E[k+1] → E[k+1]) 4 (ν.map S) :=
      (memLp_map_measure_iff continuous_id.aestronglyMeasurable S.continuous.measurable.aemeasurable).mpr
        (hM.continuousLinearMap_comp S)
    rw [crossoverFreeWeylEulerCoordinateLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]
    exact hMS.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)
  · intro d
    rcases d with i | d
    · exact tendsto_crossoverFreeWeylEulerCoordinateLaw_diagonal_mean k i
    · apply tendsto_crossoverFreeWeylEulerCoordinateLaw_shear_mean k d
      filter_upwards [hFourth] with T ⟨hM,_⟩
      let L : E[k+1] →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr d)
      change Integrable (fun u ↦ L (id u)) _
      exact (hM.continuousLinearMap_comp L).integrable (by norm_num)
  · exact tendsto_crossoverFreeWeylEulerCoordinateLaw_covariance_of_normalized_fourth k hFourth
  · exact tendsto_crossoverFreeWeylEulerCoordinateLaw_cubic_of_normalized_fourth k hFourth

end NHBandPoisson
