module

public import NHBandPoisson.CrossoverConeActualEulerGaussianTangent
public import NHBandPoisson.CrossoverSignedWeakMoments

/-! A uniform fourth moment for the normalized actual coordinates
controls both covariance convergence and the cubic generator error. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]

private theorem memLp_coordinate_product_of_fourth {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} (hM : MemLp (id : EuclideanSpace ℝ ι → _) 4 μ) (i j : ι) :
    MemLp (fun u : EuclideanSpace ℝ ι ↦ u i * u j) 2 μ := by
  have h (i : ι) : MemLp (fun u : EuclideanSpace ℝ ι ↦ u i) 4 μ := by
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    change MemLp (fun u ↦ L (id u)) 4 μ
    exact hM.continuousLinearMap_comp L
  let _ : ENNReal.HolderTriple (4:ℝ≥0∞) 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    norm_num [ENNReal.toReal_add,ENNReal.toReal_inv]⟩
  exact (h i).mul (h j)

private theorem coordinate_product_sq_le_norm_fourth {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) (i j : ι) :
    (u i * u j) ^ 2 ≤ ‖u‖ ^ 4 := by
  have h (i : ι) : |u i| ≤ ‖u‖ := by simpa only [← Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hprod : |u i * u j| ≤ ‖u‖ ^ 2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (h i) (h j) (abs_nonneg _) (norm_nonneg _)
  calc
    _ ≤ (‖u‖ ^ 2) ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hprod 2
    _ = _ := by ring

private theorem integral_stdGaussian_coordinate_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) :
    (∫ u : EuclideanSpace ℝ ι, u i * u j ∂(stdGaussian (EuclideanSpace ℝ ι))) =
      (1 : Matrix ι ι ℝ) i j := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  let L (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
  have hI (i : ι) : MemLp (fun u : EuclideanSpace ℝ ι ↦ u i) 2 μ := by
    change MemLp (fun u ↦ L i (id u)) 2 μ
    exact IsGaussian.memLp_two_id.continuousLinearMap_comp (L i)
  have hMean (i : ι) : (∫ u : EuclideanSpace ℝ ι, u i ∂μ) = 0 := by
    change (∫ u,L i (id u) ∂μ) = 0
    rw [(L i).integral_comp_comm IsGaussian.integrable_id]
    rw [show (∫ u : EuclideanSpace ℝ ι,id u ∂μ) = 0 from integral_id_stdGaussian,map_zero]
  have hCov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
    (Matrix.PosSemidef.one (n := ι) (R := ℝ)) i j
  rw [multivariateGaussian_zero_one,covariance_eq_sub (hI i) (hI j),hMean,hMean,zero_mul,sub_zero] at hCov
  exact hCov

theorem tendsto_crossoverFreeWeylNormalizedEulerCoordinateLaw_covariance
    (k : ℕ) {B : ℝ}
    (hFourth : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      MemLp (id : E[k+1] → E[k+1]) 4 (crossoverFreeWeylNormalizedEulerCoordinateLaw T k) ∧
      (∫ u : E[k+1], ‖u‖ ^ 4 ∂(crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])) ≤ B)
    (i j : K[k+1]) :
    Tendsto (fun T ↦ ∫ u : E[k+1], u i * u j
      ∂(crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1]))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : Matrix K[k+1] K[k+1] ℝ) i j)) := by
  let g (u : E[k+1]) := u i * u j
  have hg : Continuous g := (EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj j).continuous
  have hG : Integrable g (stdGaussian E[k+1]) :=
    (memLp_coordinate_product_of_fourth (IsGaussian.memLp_id _ 4 (by norm_num)) i j).integrable (by norm_num)
  have hBound : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      MemLp g 2 (crossoverFreeWeylNormalizedEulerCoordinateLaw T k) ∧
      (∫ u,g u ^ 2 ∂(crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])) ≤ B := by
    filter_upwards [hFourth] with T ⟨hM,hB⟩
    have hProduct := memLp_coordinate_product_of_fourth hM i j
    refine ⟨hProduct,(integral_mono hProduct.integrable_sq (hM.integrable_norm_pow (by decide)) ?_).trans hB⟩
    exact fun u ↦ coordinate_product_sq_le_norm_fourth u i j
  rw [← integral_stdGaussian_coordinate_product i j]
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro s hs
  exact tendsto_integral_signed_of_weakProbability_of_square_bound
    ((tendsto_crossoverFreeWeylNormalizedEulerCoordinateLaw_zero k).comp hs) hg hG (hs.eventually hBound)

theorem tendsto_crossoverFreeWeylEulerCoordinateLaw_covariance_of_normalized_fourth
    (k : ℕ) {B : ℝ}
    (hFourth : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      MemLp (id : E[k+1] → E[k+1]) 4 (crossoverFreeWeylNormalizedEulerCoordinateLaw T k) ∧
      (∫ u : E[k+1], ‖u‖ ^ 4 ∂(crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])) ≤ B)
    (i j : K[k+1]) :
    Tendsto (fun T ↦ (∫ u : E[k+1], u i * u j ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) / T)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : Matrix K[k+1] K[k+1] ℝ) i j)) := by
  refine (tendsto_crossoverFreeWeylNormalizedEulerCoordinateLaw_covariance k hFourth i j).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  let μ := (crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])
  let S : E[k+1] →L[ℝ] E[k+1] := Real.sqrt T • ContinuousLinearMap.id ℝ E[k+1]
  let f (u : E[k+1]) := u i * u j
  have hf : Continuous f := (EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj j).continuous
  have hScale (u : E[k+1]) : f (S u) = T * f u := by
    change (Real.sqrt T * u i)*(Real.sqrt T * u j) = _
    have he : Real.sqrt T ^ 2 = T := Real.sq_sqrt (show 0 < T from hT).le
    calc (Real.sqrt T * u i)*(Real.sqrt T * u j) = Real.sqrt T^2 * f u := by unfold f; ring
      _ = _ := by rw [he]
  change (∫ u,f u ∂μ) = (∫ u,f u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) / T
  rw [crossoverFreeWeylEulerCoordinateLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]
  change _ = (∫ u,f u ∂μ.map S) / T
  rw [integral_map S.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  simp_rw [hScale]
  rw [integral_const_mul,mul_div_cancel_left₀ _ (show 0 < T from hT).ne']

theorem tendsto_crossoverFreeWeylEulerCoordinateLaw_cubic_of_normalized_fourth
    (k : ℕ) {B : ℝ}
    (hFourth : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      MemLp (id : E[k+1] → E[k+1]) 4 (crossoverFreeWeylNormalizedEulerCoordinateLaw T k) ∧
      (∫ u : E[k+1], ‖u‖ ^ 4 ∂(crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])) ≤ B) :
    Tendsto (fun T ↦ (∫ u : E[k+1], ‖u‖ ^ 3 ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) / T)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hSq : Tendsto (fun T : ℝ ↦ (1+B) * Real.sqrt T) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Real.sqrt_zero,mul_zero] using h.const_mul (1+B)
  refine squeeze_zero' ?_ ?_ hSq
  · filter_upwards [self_mem_nhdsWithin] with T hT
    exact div_nonneg (integral_nonneg fun _ ↦ by positivity) (show 0 < T from hT).le
  · filter_upwards [self_mem_nhdsWithin,hFourth] with T hT ⟨hM,hB⟩
    let μ := (crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])
    let S : E[k+1] →L[ℝ] E[k+1] := Real.sqrt T • ContinuousLinearMap.id ℝ E[k+1]
    let f (u : E[k+1]) := ‖u‖ ^ 3
    have hf : Continuous f := continuous_norm.pow 3
    have hScale (u : E[k+1]) : f (S u) = Real.sqrt T ^ 3 * f u := by
      change ‖Real.sqrt T • u‖ ^ 3 = _
      rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow]
    have hM₃ : Integrable f μ :=
      (hM.mono_exponent (by norm_num : (3:ℝ≥0∞) ≤ 4)).integrable_norm_pow (by decide)
    have hM₄ : Integrable (fun u : E[k+1] ↦ ‖u‖ ^ 4) μ := hM.integrable_norm_pow (by decide)
    have hBd : (∫ u, f u ∂μ) ≤ 1 + B := by
      have hL (u : E[k+1]) : f u ≤ 1 + ‖u‖ ^ 4 := by
        change ‖u‖ ^ 3 ≤ 1 + ‖u‖ ^ 4
        by_cases hu : ‖u‖ ≤ 1
        · have h₃ : ‖u‖ ^ 3 ≤ (1:ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hu 3
          simp only [one_pow] at h₃
          linarith [pow_nonneg (norm_nonneg u) 4]
        · have h₄ : ‖u‖ ^ 3 ≤ ‖u‖ ^ 4 := by
            rw [show (4:ℕ) = 3+1 by decide,pow_succ]
            exact le_mul_of_one_le_right (by positivity) (le_of_not_ge hu)
          exact h₄.trans (le_add_of_nonneg_left zero_le_one)
      calc
        _ ≤ ∫ u : E[k+1], 1 + ‖u‖ ^ 4 ∂μ :=
          integral_mono hM₃ ((integrable_const (1:ℝ)).add hM₄) hL
        _ = 1 + ∫ u : E[k+1], ‖u‖ ^ 4 ∂μ := by
          rw [integral_add (integrable_const _) hM₄,integral_const,probReal_univ,one_smul]
        _ ≤ _ := add_le_add_right hB _
    have hTs : Real.sqrt T ^ 3 / T = Real.sqrt T := by
      rw [pow_succ,Real.sq_sqrt (show 0 < T from hT).le,mul_div_cancel_left₀ _ (show 0 < T from hT).ne']
    rw [crossoverFreeWeylEulerCoordinateLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]
    change (∫ u,f u ∂μ.map S) / T ≤ _
    rw [integral_map S.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
    simp_rw [hScale]
    rw [integral_const_mul,mul_comm (Real.sqrt T ^ 3),mul_div_assoc,hTs]
    exact mul_le_mul_of_nonneg_right hBd (Real.sqrt_nonneg _)

end NHBandPoisson
