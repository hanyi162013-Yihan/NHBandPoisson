module

public import NHBandPoisson.GaussianEvenExponentialMoments
public import NHBandPoisson.OpenPathFlatEndpointSecondMoment
public import NHBandPoisson.OpenPathCompensatedEndpointTilt

/-! Gaussian endpoint cosh moments at the variance scale of a long open chain. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem openPathFlatGaussian_endpointCoshDiv_moments {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {W : ℝ} (_hW : 0 < W) (n : ℕ) (t : ℝ) :
    let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
    let p : ℝ := ((n + 1 : ℕ) : ℝ) / W
    let A := (openPathFlatEndpointVariance q 1 n : ℝ) * (t * (Real.sqrt W)⁻¹) ^ 2 / 2
    let ψ (x : Fin (n + 1) → ℝ) := (Real.cosh (t * scaledOpenPathEndpoint W x) - 1) / p
    Integrable ψ μ ∧ Integrable (fun x ↦ ψ x ^ 2) μ ∧
      (∫ x, ψ x ∂μ) = (Real.exp A - 1) / p ∧
      (∫ x, ψ x ^ 2 ∂μ) = ((Real.exp A - 1) / p) ^ 2 * ((Real.exp A) ^ 2 + 2 * Real.exp A + 3) / 2 := by
  intro μ p A ψ
  let X := Fin (n + 1) → ℝ
  let S (x : X) := ∑ i, x i
  let d := openPathFlatEndpointVariance q 1 n
  let t' := t * (Real.sqrt W)⁻¹
  let C (x : ℝ) := (Real.cosh (t' * x) - 1) / p
  have hS : Measurable S := by unfold S X; fun_prop
  have hC : Measurable C := by unfold C; fun_prop
  have hMap : μ.map S = gaussianReal 0 d := openPathFlatQuadraticIncrementLaw_map_ofLp_sum hq hq' n
  have hEq (x : X) : ψ x = C (S x) := by
    unfold ψ C scaledOpenPathEndpoint t' S
    rw [mul_assoc]
  obtain ⟨hI, hJ, h₁, h₂⟩ := gaussianReal_cosh_sub_one_moments d t'
  rw [show ψ = C ∘ S from funext hEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (integrable_map_measure hC.aestronglyMeasurable hS.aemeasurable).mp
    rw [hMap]
    exact hI.div_const p
  · apply (integrable_map_measure (hC.pow_const 2).aestronglyMeasurable hS.aemeasurable).mp
    rw [hMap]
    unfold C
    simp_rw [div_pow]
    exact hJ.div_const _
  · change (∫ x : X, C (S x) ∂μ) = _
    rw [← integral_map hS.aemeasurable hC.aestronglyMeasurable, hMap]
    unfold C
    rw [integral_div, h₁]
  · change (∫ x : X, C (S x) ^ 2 ∂μ) = _
    rw [← integral_map hS.aemeasurable (hC.pow_const 2).aestronglyMeasurable, hMap]
    unfold C
    simp_rw [div_pow]
    rw [integral_div, h₂]
    ring

theorem openPathFlatGaussian_endpointCoshDiv_limits {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (hp₀ : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0)) (t : ℝ) :
    let μ (n : ℕ) := (openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp)
    let p (n : ℕ) : ℝ := ((k n + 1 : ℕ) : ℝ) / W n
    let ψ (n : ℕ) (x : Fin (k n + 1) → ℝ) := (Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1) / p n
    let c := (t ^ 2 / 2) * (3 / (2 * (1 - q)))
    Tendsto (fun n ↦ ∫ x, ψ n x ∂μ n) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ ∫ x, ψ n x ^ 2 ∂μ n) atTop (𝓝 (3 * c ^ 2)) := by
  intro μ p ψ c
  let D (n : ℕ) := (t ^ 2 / 2) * ((openPathFlatEndpointVariance q 1 (k n) : ℝ) / ((k n + 1 : ℕ) : ℝ))
  let A (n : ℕ) := p n * D n
  let e (n : ℕ) := Real.exp (A n)
  have hp (n : ℕ) : 0 < p n := div_pos (by positivity) (hW n)
  have hCoeff (n : ℕ) : (openPathFlatEndpointVariance q 1 (k n) : ℝ) *
      (t * (Real.sqrt (W n))⁻¹) ^ 2 / 2 = A n := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (hW n).le]
    unfold A p D
    field_simp [(hW n).ne', show ((k n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  have hD : Tendsto D atTop (𝓝 c) :=
    (tendsto_openPathFlatEndpointVariance_div_length hq hq' k hk).const_mul _
  have hA : Tendsto A atTop (𝓝 0) := by simpa only [zero_mul] using hp₀.mul hD
  have he : Tendsto e atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hA
  have hSlope : Tendsto (fun n ↦ (e n - 1) / p n) atTop (𝓝 c) := by
    by_cases ht : t = 0
    · simpa only [D, ht, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, A, mul_zero,
        e, Real.exp_zero, sub_self, c] using tendsto_const_nhds (x := (0 : ℝ))
    have hc : 0 < c := mul_pos (half_pos (sq_pos_of_ne_zero ht)) (by positivity [sub_pos.mpr hq'])
    have hDA : ∀ᶠ n in atTop, 0 < D n := hD.eventually (Ioi_mem_nhds hc)
    have hRight : Tendsto A atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hA, ?_⟩
      filter_upwards [hDA] with n hn
      exact mul_pos (hp n) hn
    have hExp : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[>] 0) (𝓝 1) := by
      have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
      simpa only [Real.exp_zero, zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
    have h := (hExp.comp hRight).mul hD
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hDA] with n hn
    change (e n - 1) / (p n * D n) * D n = (e n - 1) / p n
    field_simp [(hp n).ne', hn.ne']
  have hPoly : Tendsto (fun n ↦ ((e n) ^ 2 + 2 * e n + 3) / 2) atTop (𝓝 3) := by
    convert (((he.pow 2).add (he.const_mul 2)).add_const 3).div_const 2 using 1
    norm_num
  have hSq := (hSlope.pow 2).mul hPoly
  rw [mul_comm (c ^ 2) 3] at hSq
  refine ⟨hSlope.congr fun n ↦ ?_, hSq.congr ?_⟩
  · have h := (openPathFlatGaussian_endpointCoshDiv_moments hq hq' (hW n) (k n) t).2.2.1
    rw [hCoeff n] at h
    exact h.symm
  · intro n
    have h := (openPathFlatGaussian_endpointCoshDiv_moments hq hq' (hW n) (k n) t).2.2.2
    rw [hCoeff n] at h
    change ((e n - 1) / p n) ^ 2 * (((e n) ^ 2 + 2 * e n + 3) / 2) = _
    rw [← mul_div_assoc]
    exact h.symm

end NHBandPoisson
