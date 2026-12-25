module

public import NHBandPoisson.CrossoverConeActualEulerFourthBound

/-! The actual free increment has the complete Cholesky-coordinate
generator on smooth compactly supported tests of its coordinates. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]

theorem tendsto_crossoverFreeWeylEulerCoordinateLaw_generator (k : ℕ)
    (G : E[k+1] → ℝ) (hG : ContDiff ℝ 3 G) (hSupp : HasCompactSupport G) :
    let e (d : K[k+1]) := (PiLp.single 2 d 1 : E[k+1])
    let a : E[k+1] := WithLp.toLp 2 (fun d ↦ fderiv ℝ G 0 (e d))
    let Q : Matrix K[k+1] K[k+1] ℝ := fun d j ↦ fderiv ℝ (fderiv ℝ G) 0 (e d) (e j)
    Tendsto (fun T ↦ ((∫ u, G u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) - G 0) / T)
      (𝓝[>] (0 : ℝ)) (𝓝 (crossoverCholeskyEulerGenerator (k+1) a Q)) := by
  intro e a Q
  obtain ⟨B,hB⟩ := exists_crossoverFreeWeylNormalizedEulerCoordinateLaw_fourth_le k
  let ν (T : ℝ) := crossoverFreeWeylNormalizedEulerCoordinateLaw T k
  have hUpper : ∀ᶠ T : ℝ in 𝓝[>] (0:ℝ), T < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hFourth : ∀ᶠ T in 𝓝[>] (0 : ℝ), MemLp (id : E[k+1] → E[k+1]) 4 (ν T) ∧
      (∫ u : E[k+1], ‖u‖^4 ∂(ν T : Measure E[k+1])) ≤ B := by
    filter_upwards [self_mem_nhdsWithin,hUpper] with T hT h₁
    exact hB (show 0 < T from hT) h₁.le
  obtain ⟨C,_,hRem⟩ := exists_crossoverGaussianQuadraticRemainder G hG hSupp
  have hJet : crossoverCholeskyEulerGenerator (k+1) a Q =
      (∑ d, a d * crossoverCholeskyEulerDrift (k+1) d) + (1/2:ℝ)*Q.trace := by
    unfold crossoverCholeskyEulerGenerator Matrix.trace Matrix.diag
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    change (1/2:ℝ)*(Q d d + crossoverCholeskyFlowDivergence (k+1) d * a d) =
      a d * (crossoverCholeskyFlowDivergence (k+1) d/2) + (1/2:ℝ)*Q d d
    ring
  rw [hJet]
  apply tendsto_crossoverGaussianJet_generator_of_moments _ _ G hG.continuous a Q hRem
  · filter_upwards [hFourth] with T ⟨hT,_⟩
    let S : E[k+1] →L[ℝ] E[k+1] := Real.sqrt T • ContinuousLinearMap.id ℝ E[k+1]
    have hScale : MemLp (id : E[k+1] → E[k+1]) 4 ((ν T : Measure E[k+1]).map S) :=
      (memLp_map_measure_iff continuous_id.aestronglyMeasurable S.continuous.measurable.aemeasurable).mpr
        (hT.continuousLinearMap_comp S)
    rw [crossoverFreeWeylEulerCoordinateLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]
    exact hScale.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)
  · intro d
    rcases d with i | d
    · exact tendsto_crossoverFreeWeylEulerCoordinateLaw_diagonal_mean k i
    · apply tendsto_crossoverFreeWeylEulerCoordinateLaw_shear_mean k d
      filter_upwards [hFourth] with T ⟨hT,_⟩
      let L : E[k+1] →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr d)
      change Integrable (fun u ↦ L (id u)) _
      exact (hT.continuousLinearMap_comp L).integrable (by norm_num)
  · exact tendsto_crossoverFreeWeylEulerCoordinateLaw_covariance_of_normalized_fourth k hFourth
  · exact tendsto_crossoverFreeWeylEulerCoordinateLaw_cubic_of_normalized_fourth k hFourth

end NHBandPoisson
