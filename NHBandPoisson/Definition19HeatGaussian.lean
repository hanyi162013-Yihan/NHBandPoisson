module

public import NHBandPoisson.CrossoverCompactHeatGaussianDensity
public import NHBandPoisson.CrossoverConeSpectralEulerCutoff

/-! The Gaussian step in orthonormal exponential coordinates has generator
one half the trace of the Hessian. A cutoff bounds its Taylor remainder
without a global bound on derivatives of the test. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "E" => EuclideanSpace ℝ I
local notation "G" => ComplexUnitary (Fin k)

/-- Pull a test on the unitary group back to the Frobenius coordinates. -/
def definition19NormalTest (f : G → ℝ) (x : E) : ℝ :=
  f (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates 1 (WithLp.ofLp x)))

/-- Trace of the Hessian in normal coordinates at the identity. -/
def definition19UnitaryLaplacian (f : G → ℝ) : ℝ :=
  ∑ i : I, fderiv ℝ (fderiv ℝ (definition19NormalTest f)) 0
    (PiLp.single 2 i 1) (PiLp.single 2 i 1)

private theorem definition19_bounded_remainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → ℝ) (hF : ContDiff ℝ 3 F)
    {B : ℝ} (hB : ∀ u, |F u| ≤ B) :
    let e (i : ι) := (PiLp.single 2 i 1 : EuclideanSpace ℝ ι)
    let a : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ fderiv ℝ F 0 (e i))
    let Q : Matrix ι ι ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ F) 0 (e i) (e j)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |F u - crossoverGaussianQuadraticJet (F 0) a Q u| ≤ C * ‖u‖ ^ 3 := by
  intro e a Q
  let b : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨1,2,by norm_num,by norm_num⟩
  let H := (b : EuclideanSpace ℝ ι → ℝ) * F
  have hH : ContDiff ℝ 3 H := b.contDiff.mul hF
  have hNear : H =ᶠ[𝓝 0] F := b.eventuallyEq_one.mono fun u hu ↦ by
    change b u = 1 at hu
    change b u * F u = F u
    rw [hu,one_mul]
  obtain ⟨C,hC,hR⟩ := exists_crossoverGaussianQuadraticRemainder H hH b.hasCompactSupport.mul_right
  rw [hNear.eq_of_nhds, hNear.fderiv_eq (𝕜 := ℝ), (hNear.fderiv (𝕜 := ℝ)).fderiv_eq] at hR
  have hB₀ := (abs_nonneg _).trans (hB 0)
  refine ⟨B+C,add_nonneg hB₀ hC,fun u ↦ ?_⟩
  have hdiff : |F u - H u| ≤ B * ‖u‖ ^ 3 := by
    by_cases hu : ‖u‖ ≤ 1
    · have hb : b u = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hu)
      change |F u - b u * F u| ≤ _
      rw [hb,one_mul,sub_self,abs_zero]
      positivity
    · have hb : 0 ≤ 1 - b u := sub_nonneg.mpr b.le_one
      change |F u - b u * F u| ≤ _
      rw [← one_sub_mul,abs_mul,abs_of_nonneg hb]
      exact mul_le_mul (by linarith [b.nonneg' u] : 1 - b u ≤ 1) (hB u) (abs_nonneg _) zero_le_one
        |>.trans ((one_mul B).trans_le (le_mul_of_one_le_right hB₀ (one_le_pow₀ (le_of_not_ge hu))))
  rw [add_mul]
  exact (abs_sub_le _ (H u) _).trans (add_le_add hdiff (hR u))

set_option maxHeartbeats 1800000 in
theorem definition19_heat_gaussian (f : G → ℝ) (hf : Continuous f)
    (hg : ContDiff ℝ 3 (definition19NormalTest f)) :
    Tendsto (fun t : ℝ ↦ ((∫ x, f (ginibreHermitianCoordinateExp
      (crossoverCompactHeatCoordinates t x)) ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)) - f 1)/t)
      (𝓝[>] (0:ℝ)) (𝓝 ((1/2:ℝ) * definition19UnitaryLaplacian f)) := by
  let F := definition19NormalTest f
  let e (i : I) := (PiLp.single 2 i 1 : E)
  let a : E := WithLp.toLp 2 (fun i ↦ fderiv ℝ F 0 (e i))
  let Q : Matrix I I ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ F) 0 (e i) (e j)
  obtain ⟨B,hB⟩ := (isCompact_range hf.abs).bddAbove
  have hBound (u : E) : |F u| ≤ B := hB ⟨ginibreHermitianCoordinateExp
    (crossoverCompactHeatCoordinates 1 (WithLp.ofLp u)),rfl⟩
  obtain ⟨C,hC,hR⟩ := definition19_bounded_remainder F hg hBound
  have h := tendsto_crossoverGaussianEulerTest_generator F hg.continuous (F 0) a 0 Q hC hR
  have hQ : Q.trace = definition19UnitaryLaplacian f := rfl
  simp only [PiLp.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,hQ] at h
  have hS : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.sqrt_pos.2 ht
  have h0 : F 0 = f 1 := by
    have hz : crossoverCompactHeatCoordinates 1 (0 : I → ℝ) = 0 := by
      ext p; simp [crossoverCompactHeatCoordinates]
    change f (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates 1 (0 : I → ℝ))) = _
    rw [hz,ginibreHermitianCoordinateExp_zero]
  refine (h.comp hS).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  have hm : Measurable (WithLp.toLp 2 : (I → ℝ) → E) :=
    (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
  have hF : Continuous (fun x : E ↦ F (crossoverGaussianEulerVector (Real.sqrt t) 0 x)) :=
    hg.continuous.comp (continuous_crossoverGaussianEulerVector (Real.sqrt t) 0)
  rw [Function.comp_apply,Real.sq_sqrt ht₀.le,h0,multivariateGaussian_zero_one,
      ← map_pi_eq_stdGaussian,integral_map hm.aemeasurable hF.aestronglyMeasurable]
  have hstep (x : I → ℝ) : F (crossoverGaussianEulerVector (Real.sqrt t) 0 (WithLp.toLp 2 x)) =
      f (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x)) := by
    rw [crossoverGaussianEulerVector,smul_zero,add_zero]
    unfold F definition19NormalTest
    congr 2
    ext i
    simp [crossoverCompactHeatCoordinates]
  simp_rw [hstep]

end NHBandPoisson
