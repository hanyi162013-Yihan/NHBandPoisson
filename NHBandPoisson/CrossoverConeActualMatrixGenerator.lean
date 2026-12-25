module

public import NHBandPoisson.CrossoverConeMatrixGenerator
public import NHBandPoisson.CrossoverConeActualCoordinateGenerator
public import NHBandPoisson.CrossoverConeActualRadialGenerator

/-! The actual cone transition has the full matrix generator on
bounded smooth matrix observables at every starting factor. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem crossoverFreeWeylEulerCoordinateLaw_map_factor_gram {T : ℝ} (hT : 0 < T)
    (k : ℕ) (A : M[k+1]) :
    (crossoverFreeWeylEulerCoordinateLaw T k).map (crossoverConeFactorGramChart A) =
      (crossoverFreeWeylConeTerminalLaw hT k).map (crossoverConeFactorCongruence A) := by
  let F (u : E[k+1]) := crossoverCholeskyGaussianIncrement (WithLp.ofLp u)
  let G (L : M[k+1]) := L * Lᴴ
  let H := crossoverConeFactorCongruence A
  have hF : Measurable F := by
    exact continuous_ginibreFrameTriangular_allRanks.measurable.comp
      (measurable_ginibreHermitianTangentOfComponents.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).continuous.measurable)
  have hG : Measurable G := (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable
  have hH : Measurable H := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (H.continuous.matrix_elem i j).measurable
  rw [crossoverFreeWeylConeTerminalLaw_eq_gram_map,← crossoverFreeWeylEulerCoordinateLaw_map_increment hT k]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change (crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1]).map _ =
    ((((crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1]).map F).map G).map H)
  rw [Measure.map_map hH hG,Measure.map_map (hH.comp hG) hF]
  congr 1
  funext u
  unfold crossoverConeFactorGramChart crossoverConeDiagonalIncrementGram
  simp only [Pi.zero_apply,zero_div,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one,one_mul]
  rfl

set_option maxHeartbeats 2100000 in
theorem tendsto_crossoverFreeWeylConeTerminalLaw_matrix_generator (k : ℕ)
    (A : M[k+1]) (g : M[k+1] → ℝ) (hg : ContDiff ℝ 3 g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    let P := A*Aᴴ
    let V (d : K[k+1]) := crossoverConeFactorCongruence A (crossoverConeGramAxisDirection d)
    Tendsto (fun T : ℝ ↦ if hT : 0 < T then
      ((∫ B, g (crossoverConeFactorCongruence A B) ∂(crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]))
        - g P) / T else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((1/2:ℝ)*(∑ d : K[k+1], fderiv ℝ (fderiv ℝ g) P (V d) (V d)) +
        ((k+1:ℕ):ℝ)/2 * fderiv ℝ g P P)) := by
  intro P V
  let Φ := crossoverConeFactorGramChart A
  have hΦ : ContDiff ℝ 3 Φ := contDiff_crossoverConeFactorGramChart A 3
  let F := g ∘ Φ
  have hF : ContDiff ℝ 3 F := hg.comp hΦ
  let b : ContDiffBump (0 : E[k+1]) := ⟨1,2,by norm_num,by norm_num⟩
  let G : E[k+1] → ℝ := (b : E[k+1] → ℝ) * F
  have hG : ContDiff ℝ 3 G := b.contDiff.mul hF
  have hSupp : HasCompactSupport G := b.hasCompactSupport.mul_right
  have hNear : G =ᶠ[𝓝 0] F := b.eventuallyEq_one.mono fun u hu ↦ by
    change b u = 1 at hu
    change b u * F u = F u
    rw [hu,one_mul]
  have hBdd : BddAbove (Set.range (fun u ↦ ‖G u‖)) :=
    hG.continuous.norm.bddAbove_range_of_hasCompactSupport hSupp.norm
  obtain ⟨D,hD⟩ := hBdd
  have hErr := tendsto_crossoverFreeWeylEulerCoordinateLaw_cutoff_error k F G hF.continuous.measurable
    hG.continuous.measurable (fun u ↦ hC _) (fun u ↦ hD ⟨u,rfl⟩) hNear.symm
  have hGen := tendsto_crossoverFreeWeylEulerCoordinateLaw_generator k G hG hSupp
  simp only at hGen
  rw [hNear.eq_of_nhds,hNear.fderiv_eq (𝕜 := ℝ), (hNear.fderiv (𝕜 := ℝ)).fderiv_eq] at hGen
  rw [crossoverCholeskyEulerGenerator_coneFactorGramChart A g hg] at hGen
  have hF₀ : F 0 = g P := by
    change g (Φ 0) = _
    rw [show Φ 0 = P from crossoverConeFactorGramChart_zero A]
  have hCoord : Tendsto (fun T ↦ ((∫ u, F u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) -
        F 0) / T) (𝓝[>] (0 : ℝ))
      (𝓝 ((1/2:ℝ)*(∑ d : K[k+1], fderiv ℝ (fderiv ℝ g) P (V d) (V d)) +
        ((k+1:ℕ):ℝ)/2 * fderiv ℝ g P P)) := by
    simpa only [zero_add] using (hErr.add hGen).congr (fun T ↦ by ring)
  rw [hF₀] at hCoord
  have hΦm : Measurable Φ := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (hΦ.continuous.matrix_elem i j).measurable
  have hgM : Measurable g := by
    let g₀ (x : Fin (k+1) → Fin (k+1) → ℂ) := g x
    change Measurable g₀
    have hg₀ : Continuous g₀ := hg.continuous
    exact hg₀.measurable
  have hA : Measurable (crossoverConeFactorCongruence A) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact ((crossoverConeFactorCongruence A).continuous.matrix_elem i j).measurable
  apply hCoord.congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT₀ : 0 < T := hT
  rw [dite_eq_left hT₀]
  have hMap := crossoverFreeWeylEulerCoordinateLaw_map_factor_gram hT₀ k A
  have hEq := congrArg (fun μ : ProbabilityMeasure M[k+1] ↦ ∫ y, g y ∂(μ : Measure M[k+1])) hMap
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    integral_map hΦm.aemeasurable hgM.aestronglyMeasurable,
    integral_map hA.aemeasurable hgM.aestronglyMeasurable] at hEq
  change ((∫ u, g (Φ u) ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) - g P) / T = _
  rw [hEq]

end NHBandPoisson
