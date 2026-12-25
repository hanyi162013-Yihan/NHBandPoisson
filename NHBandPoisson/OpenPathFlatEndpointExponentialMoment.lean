module

public import NHBandPoisson.OpenPathFlatEndpointSecondMoment
public import NHBandPoisson.OpenPathCompensatedEndpointTilt

/-! Under the flat Gaussian, every fixed exponential of the
unscaled endpoint has a bounded moment and converges in mean to one. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem openPathFlatGaussian_endpointExpMoment {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (W : ℝ) (n : ℕ) (t : ℝ) :
    let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
    let A := (openPathFlatEndpointVariance q 1 n : ℝ) * (t * (Real.sqrt W)⁻¹) ^ 2 / 2
    Integrable (fun x ↦ Real.exp (t * scaledOpenPathEndpoint W x)) μ ∧
      (∫ x, Real.exp (t * scaledOpenPathEndpoint W x) ∂μ) = Real.exp A := by
  intro μ A
  let X := Fin (n + 1) → ℝ
  let S (x : X) := ∑ i, x i
  let v := openPathFlatEndpointVariance q 1 n
  let t' := t * (Real.sqrt W)⁻¹
  let f (x : ℝ) := Real.exp (t' * x)
  have hS : Measurable S := by unfold S X; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hQ : μ.map S = gaussianReal 0 v := openPathFlatQuadraticIncrementLaw_map_ofLp_sum hq hq' n
  have hE (x : X) : Real.exp (t * scaledOpenPathEndpoint W x) = f (S x) := by
    unfold f S t' scaledOpenPathEndpoint
    rw [mul_assoc]
  simp_rw [hE]
  refine ⟨?_, ?_⟩
  · change Integrable (f ∘ S) μ
    apply (integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable).mp
    rw [hQ]
    exact integrable_exp_mul_gaussianReal t'
  · change (∫ x : X, f (S x) ∂μ) = _
    rw [← integral_map hS.aemeasurable hf.aestronglyMeasurable, hQ]
    change mgf id (gaussianReal 0 v) t' = _
    simp only [mgf_id_gaussianReal, zero_mul, zero_add, A, v, t']

theorem tendsto_openPathFlatGaussian_endpointExpMoment {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (hp : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ ∫ x, Real.exp (t * scaledOpenPathEndpoint (W n) x)
      ∂((openPathFlatQuadraticIncrementLaw q 1 (k n)).map (fun x ↦ x.ofLp))) atTop (𝓝 1) := by
  let D (n : ℕ) := (openPathFlatEndpointVariance q 1 (k n) : ℝ) / ((k n + 1 : ℕ) : ℝ)
  have hD : Tendsto D atTop (𝓝 (3 / (2 * (1 - q)))) := tendsto_openPathFlatEndpointVariance_div_length hq hq' k hk
  have h := ((hp.mul hD).const_mul (t ^ 2 / 2))
  simp only [zero_mul, mul_zero] at h
  have hE := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at hE
  refine hE.congr fun n ↦ ?_
  rw [(openPathFlatGaussian_endpointExpMoment hq hq' (W n) (k n) t).2]
  apply congrArg Real.exp
  change (t ^ 2 / 2) * (((k n + 1 : ℕ) : ℝ) / W n * D n) =
    (openPathFlatEndpointVariance q 1 (k n) : ℝ) * (t * (Real.sqrt (W n))⁻¹) ^ 2 / 2
  rw [mul_pow, inv_pow, Real.sq_sqrt (hW n).le]
  unfold D
  field_simp [(hW n).ne', show ((k n + 1 : ℕ) : ℝ) ≠ 0 by positivity]

end NHBandPoisson
