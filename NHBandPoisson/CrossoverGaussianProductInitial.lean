module

public import NHBandPoisson.GinibreFiniteProductDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Product Gaussian laws with a linear drift and vanishing variance
converge weakly to the point mass at the initial vector. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

theorem crossoverGaussianProduct_integral {k : ℕ} {T : ℝ} (hT : 0 < T)
    (m : Fin k → ℝ) (f : BoundedContinuousFunction (Fin k → ℝ) ℝ) :
    let ν := Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))
    Integrable (fun y ↦ (∏ i, gaussianPDFReal (m i) T.toNNReal (y i)) * f y) ν ∧
    (∫ y, (∏ i, gaussianPDFReal (m i) T.toNNReal (y i)) * f y ∂ν) =
      ∫ y, f y ∂Measure.pi (fun i ↦ gaussianReal (m i) T.toNNReal) := by
  intro ν
  let v := T.toNNReal
  let μ := Measure.pi (fun i ↦ gaussianReal (m i) v)
  let d (y : Fin k → ℝ) := ∏ i, gaussianPDF (m i) v (y i)
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hT).ne'
  have hGauss (i : Fin k) : gaussianReal (m i) v = volume.withDensity (gaussianPDF (m i) v) :=
    gaussianReal_of_var_ne_zero _ hv
  have hFinite (i : Fin k) : SigmaFinite (volume.withDensity (gaussianPDF (m i) v)) := by
    rw [← hGauss i]
    infer_instance
  have hD : μ = ν.withDensity d := by
    unfold μ
    simp_rw [hGauss]
    exact pi_withDensity_eq_withDensity_fin _ _ (fun i ↦ measurable_gaussianPDF _ _)
  have hMeas : Measurable d := by
    exact Finset.measurable_prod _ fun i _ ↦ (measurable_gaussianPDF _ _).comp (measurable_pi_apply i)
  have hTop : ∀ᵐ y ∂ν, d y < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.prod_lt_top (by exact fun _ _ ↦ gaussianPDF_lt_top)
  have hToReal (y : Fin k → ℝ) : (d y).toReal = ∏ i, gaussianPDFReal (m i) v (y i) := by
    simp only [d, ENNReal.toReal_prod, toReal_gaussianPDF]
  have hI : Integrable (fun y ↦ f y) μ := by
    exact (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
  rw [hD, integrable_withDensity_iff_integrable_smul' hMeas hTop] at hI
  refine ⟨?_, ?_⟩
  · simpa only [hToReal, smul_eq_mul] using hI
  · change _ = ∫ y, f y ∂μ
    rw [hD, integral_withDensity_eq_integral_toReal_smul hMeas hTop]
    simp only [hToReal, smul_eq_mul]
    rfl

private theorem map_crossoverGaussianProduct_affine {k : ℕ} {T : ℝ} (hT : 0 < T)
    (m r : Fin k → ℝ) :
    (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).map
      (fun (y : Fin k → ℝ) i ↦ (m i + T * r i) + Real.sqrt T * y i) =
      Measure.pi (fun i ↦ gaussianReal (m i + T * r i) T.toNNReal) := by
  rw [Measure.pi_map_pi (fun i ↦ (by fun_prop : Measurable (fun y : ℝ ↦
    (m i + T * r i) + Real.sqrt T * y)).aemeasurable)]
  congr 1
  funext i
  have hVar : NNReal.mk (Real.sqrt T ^ 2) (sq_nonneg _) = T.toNNReal := by
    apply Subtype.ext
    exact (Real.sq_sqrt hT.le).trans (Real.coe_toNNReal T hT.le).symm
  change Measure.map (((m i + T * r i) + ·) ∘ (Real.sqrt T * ·)) (gaussianReal 0 1) = _
  rw [← Measure.map_map (by fun_prop : Measurable ((m i + T * r i) + ·))
    (by fun_prop : Measurable (Real.sqrt T * ·))]
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_add, hVar, mul_zero, zero_add, mul_one]

theorem tendsto_integral_crossoverGaussianProduct_affine {k : ℕ}
    (m r : Fin k → ℝ) (f : BoundedContinuousFunction (Fin k → ℝ) ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ y, f y ∂Measure.pi (fun i ↦ gaussianReal (m i + t * r i) t.toNNReal))
      (𝓝[Set.Ioi 0] 0) (𝓝 (f m)) := by
  let μ := Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)
  let A (t : ℝ) (y : Fin k → ℝ) (i : Fin k) := (m i + t * r i) + Real.sqrt t * y i
  have hAc (t : ℝ) : Continuous (A t) := by
    apply continuous_pi
    intro i
    unfold A
    fun_prop
  have hT : Tendsto (fun t : ℝ ↦ ∫ y, f (A t y) ∂μ) (𝓝[Set.Ioi 0] 0) (𝓝 (f m)) := by
    have hInt : (∫ _ : Fin k → ℝ, f m ∂μ) = f m := by simp
    rw [← hInt]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
      (Eventually.of_forall fun t ↦ (f.continuous.comp (hAc t)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun y ↦ f.norm_coe_le_norm (A t y))
      (integrable_const _) ?_
    refine ae_of_all _ fun y ↦ ?_
    have hAt : Continuous (fun t ↦ A t y) := by
      apply continuous_pi
      intro i
      unfold A
      fun_prop
    have hZero : A 0 y = m := by funext i; simp [A]
    have hC : ContinuousWithinAt (fun t : ℝ ↦ f (A t y)) (Set.Ioi 0) 0 :=
      (f.continuous.comp hAt).continuousAt.continuousWithinAt
    change Tendsto (fun t : ℝ ↦ f (A t y)) (𝓝[Set.Ioi 0] 0) (𝓝 (f (A 0 y))) at hC
    rwa [hZero] at hC
  apply hT.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hMap := map_crossoverGaussianProduct_affine ht m r
  change μ.map (A t) = _ at hMap
  rw [← hMap, integral_map (hAc t).measurable.aemeasurable f.continuous.aestronglyMeasurable]

end NHBandPoisson
