module

public import NHBandPoisson.CrossoverConeActualEulerCoordinates
public import NHBandPoisson.CrossoverConeSpectralEulerCutoff

/-! Matching first and second moments with a vanishing cubic remainder
identifies the actual-step generator with the Gaussian Euler generator. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]

section moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

omit [DecidableEq ι] in
private theorem integral_quadraticJet_of_memLp {μ : Measure E} [IsProbabilityMeasure μ]
    (hM : MemLp (id : E → E) 3 μ) (c : ℝ) (a : E) (Q : Matrix ι ι ℝ) :
    Integrable (crossoverGaussianQuadraticJet c a Q) μ ∧
    (∫ u, crossoverGaussianQuadraticJet c a Q u ∂μ) =
      c + (∑ i, a i * (∫ u, u i ∂μ)) +
        (1 / 2 : ℝ) * ∑ i,∑ j, Q i j * (∫ u, u i * u j ∂μ) := by
  have hTwo (i : ι) : MemLp (fun u : E ↦ u i) 2 μ := by
    let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
    change MemLp (fun u : E ↦ L (id u)) 2 μ
    exact (hM.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).continuousLinearMap_comp L
  have hLin (i : ι) : Integrable (fun u : E ↦ a i * u i) μ :=
    ((hTwo i).integrable (by norm_num)).const_mul _
  have hProd (i j : ι) : Integrable (fun u : E ↦ Q i j * (u i * u j)) μ :=
    ((hTwo i).integrable_mul (hTwo j)).const_mul _
  let L (u : E) := ∑ i, a i * u i
  let B (u : E) := ∑ i,∑ j, Q i j * (u i * u j)
  have hL : Integrable L μ :=
    integrable_finsetSum _ fun i _ ↦ hLin i
  have hQ (i : ι) : Integrable (fun u : E ↦ ∑ j, Q i j * (u i * u j)) μ :=
    integrable_finsetSum _ fun j _ ↦ hProd i j
  have hB : Integrable B μ :=
    integrable_finsetSum _ fun i _ ↦ hQ i
  have hA : Integrable (fun u : E ↦ c + L u) μ := (integrable_const c).add hL
  have hSecond : Integrable (fun u ↦ (1 / 2 : ℝ) * B u) μ := hB.const_mul _
  constructor
  · unfold crossoverGaussianQuadraticJet
    exact hA.add hSecond
  · change (∫ u, c + L u + (1 / 2 : ℝ) * B u ∂μ) = _
    rw [integral_add hA hSecond,integral_add (integrable_const c) hL,integral_const,integral_const_mul]
    have hLeq : (∫ u,L u ∂μ) = ∑ i, a i * (∫ u : E, u i ∂μ) := by
      unfold L
      rw [integral_finsetSum _ (fun i _ ↦ hLin i)]
      simp only [integral_const_mul]
    have hBeq : (∫ u,B u ∂μ) = ∑ i,∑ j, Q i j * (∫ u : E, u i * u j ∂μ) := by
      unfold B
      rw [integral_finsetSum _ (fun i _ ↦ hQ i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ (fun j _ ↦ hProd i j)]
      simp only [integral_const_mul]
    simp only [hLeq,hBeq,probReal_univ,one_smul]

omit [DecidableEq ι] in
private theorem integral_test_sub_jet_bound {μ : Measure E} [IsProbabilityMeasure μ]
    (hM : MemLp (id : E → E) 3 μ) (f : E → ℝ) (hf : Continuous f)
    (a : E) (Q : Matrix ι ι ℝ) {C : ℝ}
    (hRem : ∀ u, |f u - crossoverGaussianQuadraticJet (f 0) a Q u| ≤ C * ‖u‖ ^ 3) :
    |(∫ u, f u ∂μ) - (∫ u, crossoverGaussianQuadraticJet (f 0) a Q u ∂μ)| ≤
      C * (∫ u : E, ‖u‖ ^ 3 ∂μ) := by
  let J := crossoverGaussianQuadraticJet (f 0) a Q
  let R (u : E) := f u - J u
  have hM₃ : Integrable (fun u : E ↦ ‖u‖ ^ 3) μ := hM.integrable_norm_pow (by decide)
  have hJ : Integrable J μ := (integral_quadraticJet_of_memLp hM (f 0) a Q).1
  have hR : Integrable R μ :=
    (hM₃.const_mul C).mono' (hf.sub (continuous_crossoverGaussianQuadraticJet (f 0) a Q)).aestronglyMeasurable
      (ae_of_all _ hRem)
  have hF : Integrable f μ := (hR.add hJ).congr (ae_of_all _ fun u ↦ sub_add_cancel _ _)
  rw [← integral_sub hF hJ,← integral_const_mul,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm R).trans
  exact integral_mono_ae hR.norm (hM₃.const_mul C) (ae_of_all _ hRem)

set_option maxHeartbeats 1500000 in
theorem tendsto_crossoverGaussianJet_generator_of_moments (ν : ℝ → ProbabilityMeasure E)
    (b : E) (f : E → ℝ) (hf : Continuous f) (a : E) (Q : Matrix ι ι ℝ)
    {C : ℝ}
    (hRem : ∀ u, |f u - crossoverGaussianQuadraticJet (f 0) a Q u| ≤ C * ‖u‖ ^ 3)
    (hM : ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (id : E → E) 3 (ν t))
    (hOne : ∀ i, Tendsto (fun t ↦ (∫ u : E, u i ∂(ν t : Measure E)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (b i)))
    (hTwo : ∀ i j, Tendsto (fun t ↦ (∫ u : E, u i * u j ∂(ν t : Measure E)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : Matrix ι ι ℝ) i j)))
    (hThree : Tendsto (fun t ↦ (∫ u : E, ‖u‖ ^ 3 ∂(ν t : Measure E)) / t) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun t ↦ ((∫ u, f u ∂(ν t : Measure E)) - f 0) / t) (𝓝[>] (0 : ℝ))
      (𝓝 ((∑ i, a i * b i) + (1 / 2 : ℝ) * Q.trace)) := by
  let J := crossoverGaussianQuadraticJet (f 0) a Q
  let R (t : ℝ) := ((∫ u, f u ∂(ν t : Measure E)) - (∫ u,J u ∂(ν t : Measure E))) / t
  let P (t : ℝ) := (∑ i,a i * ((∫ u : E, u i ∂(ν t : Measure E)) / t)) +
     (1 / 2 : ℝ) * ∑ i,∑ j,Q i j * ((∫ u : E, u i * u j ∂(ν t : Measure E)) / t)
  have hR : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hUpper : Tendsto (fun t ↦ C * ((∫ u : E, ‖u‖ ^ 3 ∂(ν t : Measure E)) / t))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa only [mul_zero] using hThree.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hUpper
    filter_upwards [self_mem_nhdsWithin,hM] with t ht htM
    have ht' : 0 < t := ht
    rw [Real.dist_eq,sub_zero]
    dsimp only [R]
    rw [abs_div,abs_of_pos ht',← mul_div_assoc]
    exact div_le_div_of_nonneg_right (integral_test_sub_jet_bound htM f hf a Q hRem) ht'.le
  have hQ : (∑ i, ∑ j, Q i j * (1 : Matrix ι ι ℝ) i j) = Q.trace := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Matrix.one_apply_ne (Ne.symm hj)]
    · simp
  have hP : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 ((∑ i,a i*b i) + (1 / 2 : ℝ) * Q.trace)) := by
    unfold P
    rw [← hQ]
    exact (tendsto_finsetSum _ fun i _ ↦ (hOne i).const_mul (a i)).add
      ((tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ (hTwo i j).const_mul (Q i j)).const_mul _)
  have hEq : (fun t ↦ ((∫ u, f u ∂(ν t : Measure E)) - f 0) / t) =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ R t + P t := by
    filter_upwards [hM] with t htM
    have hg := (integral_quadraticJet_of_memLp htM (f 0) a Q).2
    have hLinear : (∑ i,a i * ((∫ u : E, u i ∂(ν t : Measure E)) / t)) =
        (∑ i,a i * (∫ u : E, u i ∂(ν t : Measure E))) / t := by
      rw [Finset.sum_div]
      simp_rw [mul_div_assoc]
    have hQuad : (∑ i,∑ j,Q i j * ((∫ u : E, u i * u j ∂(ν t : Measure E)) / t)) =
         (∑ i,∑ j,Q i j * (∫ u : E, u i * u j ∂(ν t : Measure E))) / t := by
      simp_rw [Finset.sum_div,mul_div_assoc]
    dsimp only [R,P,J]
    rw [hg,hLinear,hQuad]
    ring
  have h := hR.add hP
  rw [zero_add] at h
  exact h.congr' hEq.symm

end moments

set_option maxHeartbeats 1500000 in
theorem exists_crossoverConeActualStep_radial_generator_of_moments (k : ℕ)
    (f : (Fin (k+1) → ℝ) → ℝ) {x : Fin (k+1) → ℝ} (hx : StrictMono x) (hf : ContDiffAt ℝ 3 f x) :
    let ν (t : ℝ) := crossoverFreeWeylEulerCoordinateLaw t k
    let b := crossoverCholeskyEulerDrift (k+1)
    (∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (id : E[k+1] → E[k+1]) 3 (ν t)) →
    (∀ d, Tendsto (fun t ↦ (∫ u : E[k+1], u d ∂(ν t : Measure E[k+1])) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (b d))) →
    (∀ d e, Tendsto (fun t ↦ (∫ u : E[k+1], u d * u e ∂(ν t : Measure E[k+1])) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : Matrix K[k+1] K[k+1] ℝ) d e))) →
    Tendsto (fun t ↦ (∫ u : E[k+1], ‖u‖ ^ 3 ∂(ν t : Measure E[k+1])) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) →
    ∃ G : E[k+1] → ℝ, ContDiff ℝ 3 G ∧ HasCompactSupport G ∧
      G =ᶠ[𝓝 0] crossoverConeSpectralEulerTest f x ∧
      Tendsto (fun t ↦ ((∫ u, G u ∂(ν t : Measure E[k+1])) - G 0) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * crossoverConeRadialLaplacian f x)) := by
  intro ν b hM hOne hTwo hThree
  obtain ⟨G,hG,hSupp,hNear,hGaussian⟩ := exists_crossoverConeSpectralEulerExtension_radial_generator f hx hf
  let e (d : K[k+1]) := (PiLp.single 2 d 1 : E[k+1])
  let a : E[k+1] := WithLp.toLp 2 (fun d ↦ fderiv ℝ G 0 (e d))
  let Q : Matrix K[k+1] K[k+1] ℝ := fun d j ↦ fderiv ℝ (fderiv ℝ G) 0 (e d) (e j)
  obtain ⟨C,hC,hRem⟩ := exists_crossoverGaussianQuadraticRemainder G hG hSupp
  have hMomentLimit := tendsto_crossoverGaussianEulerTest_generator G hG.continuous
    (G 0) a b Q hC hRem
  have hEq : (∑ d, a d * b d) + (1 / 2 : ℝ) * Q.trace =
      (1 / 2 : ℝ) * crossoverConeRadialLaplacian f x := tendsto_nhds_unique hMomentLimit hGaussian
  have hActual := tendsto_crossoverGaussianJet_generator_of_moments ν b G hG.continuous
    a Q hRem hM hOne hTwo hThree
  rw [hEq] at hActual
  exact ⟨G,hG,hSupp,hNear,hActual⟩

end NHBandPoisson
