module

public import NHBandPoisson.CrossoverConeActualMatrixGenerator
public import NHBandPoisson.CrossoverConeFactorProductClipping

/-! The clipped actual increments have the same infinitesimal Gram
drift as the untruncated cone generator on linear tests. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 2300000 in
theorem tendsto_integral_crossoverFreeWeylClippedFactorLaw_gram_drift (k : ℕ)
    {r : ℝ} (hr : 0 < r) (L : M[k+1] →L[ℝ] ℝ) :
    Tendsto (fun T ↦ (∫ A : M[k+1], L (A*Aᴴ-1)
        ∂(crossoverFreeWeylClippedFactorLaw k T r : Measure M[k+1]))/T)
      (𝓝[>] (0 : ℝ)) (𝓝 (((k+1:ℕ):ℝ)/2 * L 1)) := by
  let Φ := crossoverConeFactorGramChart (1 : M[k+1])
  let g (Q : M[k+1]) := L Q-L 1
  let F := g ∘ Φ
  let b : ContDiffBump (0 : E[k+1]) := ⟨r,2*r,hr,by linarith⟩
  let G (u : E[k+1]) := b u * F u
  let H (u : E[k+1]) := if ‖u‖ ≤ r then F u else 0
  have hg : ContDiff ℝ 3 g := L.contDiff.sub contDiff_const
  have hF : ContDiff ℝ 3 F := hg.comp (contDiff_crossoverConeFactorGramChart 1 3)
  have hG : ContDiff ℝ 3 G := b.contDiff.mul hF
  have hGc : HasCompactSupport G := b.hasCompactSupport.mul_right
  have hG₀ : G 0 = F 0 := by
    change b 0 * F 0 = F 0
    have hb₀ : b 0 = 1 := b.eventuallyEq_one.eq_of_nhds
    rw [hb₀,one_mul]
  have hF₀ : F 0 = 0 := by
    change L (Φ 0)-L 1 = 0
    rw [show Φ 0 = (1:M[k+1])*(1:M[k+1])ᴴ from crossoverConeFactorGramChart_zero 1,
      Matrix.conjTranspose_one,Matrix.mul_one,sub_self]
  have hNear : G =ᶠ[𝓝 0] F := b.eventuallyEq_one.mono fun u hu ↦ by
    change b u = 1 at hu
    change b u * F u = F u
    rw [hu,one_mul]
  have hHN : H =ᶠ[𝓝 0] G := by
    refine EventuallyEq.trans ?_ hNear.symm
    filter_upwards [Metric.ball_mem_nhds (0 : E[k+1]) hr] with u hu
    have hu' : ‖u‖ ≤ r := (by simpa only [Metric.mem_ball,dist_zero_right] using hu : ‖u‖ < r).le
    exact ite_eq_left hu'
  have hHM : Measurable H := hF.continuous.measurable.ite
    (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
  obtain ⟨D,hD⟩ : BddAbove (range (fun u ↦ ‖G u‖)) :=
    hG.continuous.norm.bddAbove_range_of_hasCompactSupport hGc.norm
  have hK : IsCompact ((fun u : E[k+1] ↦ ‖F u‖) '' Metric.closedBall (0:E[k+1]) r) :=
    (isCompact_closedBall _ _).image hF.continuous.norm
  obtain ⟨C,hC⟩ := hK.bddAbove
  have hC₀ : 0 ≤ C := (norm_nonneg (F 0)).trans
    (hC ⟨0,Metric.mem_closedBall_self hr.le,rfl⟩)
  have hBound (u : E[k+1]) : ‖H u‖ ≤ C := by
    unfold H
    split
    · apply hC
      exact ⟨u,by simpa only [Metric.mem_closedBall,dist_zero_right] using ‹‖u‖ ≤ r›,rfl⟩
    · simpa only [norm_zero] using hC₀
  have hErr := tendsto_crossoverFreeWeylEulerCoordinateLaw_cutoff_error k H G hHM
    hG.continuous.measurable hBound (fun u ↦ hD ⟨u,rfl⟩) hHN
  have hGen := tendsto_crossoverFreeWeylEulerCoordinateLaw_generator k G hG hGc
  simp only at hGen
  rw [hG₀,hF₀,hNear.fderiv_eq (𝕜 := ℝ), (hNear.fderiv (𝕜 := ℝ)).fderiv_eq] at hGen
  rw [crossoverCholeskyEulerGenerator_coneFactorGramChart 1 g hg] at hGen
  have hDg : fderiv ℝ g = fun _ ↦ L := by
    funext x
    exact ((L.hasFDerivAt (x := x)).sub_const (L 1)).fderiv
  have hD₂g : fderiv ℝ (fderiv ℝ g) = fun _ ↦ 0 := by
    rw [hDg]
    funext x
    change fderiv ℝ (Function.const M[k+1] L) x = 0
    exact fderiv_const_apply (𝕜 := ℝ) (x := x) L
  rw [hD₂g,hDg] at hGen
  simp only [_root_.zero_apply,Finset.sum_const_zero,mul_zero,zero_add,
    Matrix.conjTranspose_one,Matrix.mul_one,sub_zero] at hGen
  have hSum (T : ℝ) : (((∫ u, H u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) -
          ∫ u, G u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) / T +
        (∫ u, G u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) / T) =
      (∫ u, H u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) / T := by ring
  have hCoord := (hErr.add hGen).congr hSum
  rw [zero_add] at hCoord
  let R (u : E[k+1]) : M[k+1] := crossoverCholeskyGaussianIncrement (WithLp.ofLp u)
  have hR : Measurable R := continuous_ginibreFrameTriangular_allRanks.measurable.comp
    (measurable_ginibreHermitianTangentOfComponents.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).continuous.measurable)
  let S (u : E[k+1]) : M[k+1] := if ‖u‖ ≤ r then R u else 1
  have hS : Measurable S := hR.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
  have hRead : Measurable (fun A : M[k+1] ↦ L (A*Aᴴ-1)) := by
    let ρ (A : Fin (k+1) → Fin (k+1) → ℂ) : M[k+1] := Matrix.of A
    let ψ (A : Fin (k+1) → Fin (k+1) → ℂ) := L (ρ A*(ρ A)ᴴ-1)
    have hρ : Continuous ρ := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    change Measurable ψ
    exact (L.continuous.comp ((hρ.matrix_mul hρ.matrix_conjTranspose).sub continuous_const)).measurable
  have hEq (u : E[k+1]) : H u = L (S u*(S u)ᴴ-1) := by
    by_cases hu : ‖u‖ ≤ r
    · simp only [H,S,ite_eq_left hu,F,g,Function.comp_apply]
      have he : Φ u = R u*(R u)ᴴ := by
        unfold Φ crossoverConeFactorGramChart crossoverConeDiagonalIncrementGram
        simp only [Pi.zero_apply,zero_div,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one,Matrix.one_mul]
        change (1*(R u*(R u)ᴴ))*(1:M[k+1])ᴴ = R u*(R u)ᴴ
        rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
      rw [he,map_sub]
    · simp only [H,S,ite_eq_right hu,Matrix.conjTranspose_one,Matrix.one_mul,sub_self,map_zero]
  refine hCoord.congr (fun T ↦ ?_)
  have hI := integral_map (μ := (crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1]))
    hS.aemeasurable hRead.aestronglyMeasurable
  change (∫ A : M[k+1], L (A*Aᴴ-1) ∂(crossoverFreeWeylClippedFactorLaw k T r : Measure M[k+1])) =
    (∫ u : E[k+1], L (S u*(S u)ᴴ-1) ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) at hI
  rw [hI]
  simp_rw [hEq]

end NHBandPoisson
