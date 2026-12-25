module

public import NHBandPoisson.WeakComplexFirstMoment

/-! Uniform second moments of the return factor transfer joint
weak convergence to integrals with the return-density weight. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 2600000 in
theorem integrable_and_tendsto_crossoverReturnWeightedTest
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ→ProbabilityMeasure (X×ℝ)} {Q : ProbabilityMeasure (X×ℝ)}
    (h : Tendsto P atTop (𝓝 Q)) {B : ℝ}
    (hB : ∀ᶠ n in atTop,Integrable (fun x : X×ℝ ↦ x.2^2) (P n:Measure (X×ℝ)) ∧
      (∫ x : X×ℝ,x.2^2 ∂(P n:Measure (X×ℝ)))≤B)
    (f : BoundedContinuousFunction X ℂ) :
    Integrable (fun x : X×ℝ ↦ (x.2:ℂ)*f x.1) (Q:Measure (X×ℝ)) ∧
    Tendsto (fun n ↦ ∫ x : X×ℝ,(x.2:ℂ)*f x.1 ∂(P n:Measure (X×ℝ))) atTop
      (𝓝 (∫ x : X×ℝ,(x.2:ℂ)*f x.1 ∂(Q:Measure (X×ℝ)))) := by
  let G (x : X×ℝ) := (x.2:ℂ)*f x.1
  have hG : Continuous G := (Complex.continuous_ofReal.comp continuous_snd).mul
    (f.continuous.comp continuous_fst)
  have hP : Tendsto (fun n ↦ (P n).map G) atTop (𝓝 (Q.map G)) :=
    (ProbabilityMeasure.continuous_map hG).continuousAt.tendsto.comp h
  have hObs : Continuous (fun z : ℂ ↦ ‖z‖^2) := continuous_norm.pow 2
  have hM (x : X×ℝ) : ‖G x‖^2≤‖f‖^2*x.2^2 := by
    unfold G
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm f x.1) 2) (sq_nonneg _)
  have hSquare : ∀ᶠ n in atTop,Integrable (fun z : ℂ ↦ ‖z‖^2) ((P n).map G:Measure ℂ) ∧
      (∫ z : ℂ,‖z‖^2 ∂((P n).map G:Measure ℂ))≤‖f‖^2*B := by
    filter_upwards [hB] with n hn
    rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hObs.aestronglyMeasurable hG.measurable.aemeasurable,
      integral_map hG.measurable.aemeasurable hObs.aestronglyMeasurable]
    have hI : Integrable (fun x : X×ℝ ↦ ‖G x‖^2) (P n:Measure (X×ℝ)) :=
      (hn.1.const_mul (‖f‖^2)).mono' (hObs.comp hG).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hM x)
    refine ⟨hI,?_⟩
    calc
      _ ≤ ∫ x : X×ℝ,‖f‖^2*x.2^2 ∂(P n:Measure (X×ℝ)) := integral_mono hI (hn.1.const_mul _) hM
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hn.2 (sq_nonneg _)
  obtain ⟨hI,hT⟩ := integrable_and_tendsto_integral_id_complex_of_weak_square_bound hP hSquare
  rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure continuous_id.aestronglyMeasurable
    hG.measurable.aemeasurable] at hI
  have hIntegral (p : ProbabilityMeasure (X×ℝ)) :
      (∫ z : ℂ,z ∂(p.map G:Measure ℂ))=∫ x,G x ∂(p:Measure (X×ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map hG.measurable.aemeasurable
      (continuous_id.aestronglyMeasurable : AEStronglyMeasurable (id:ℂ→ℂ) _)
  simp_rw [hIntegral] at hT
  exact ⟨hI,hT⟩

theorem tendsto_crossoverReturnNormalizedTest
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ→ProbabilityMeasure (X×ℝ)} {Q : ProbabilityMeasure (X×ℝ)}
    (h : Tendsto P atTop (𝓝 Q)) {B : ℝ}
    (hB : ∀ᶠ n in atTop,Integrable (fun x : X×ℝ ↦ x.2^2) (P n:Measure (X×ℝ)) ∧
      (∫ x : X×ℝ,x.2^2 ∂(P n:Measure (X×ℝ)))≤B)
    (hQ : (∫ x : X×ℝ,(x.2:ℂ) ∂(Q:Measure (X×ℝ)))≠0)
    (f : BoundedContinuousFunction X ℂ) :
    Tendsto (fun n ↦
      (∫ x : X×ℝ,(x.2:ℂ)*f x.1 ∂(P n:Measure (X×ℝ)))/
      (∫ x : X×ℝ,(x.2:ℂ) ∂(P n:Measure (X×ℝ)))) atTop
      (𝓝 ((∫ x : X×ℝ,(x.2:ℂ)*f x.1 ∂(Q:Measure (X×ℝ)))/
        (∫ x : X×ℝ,(x.2:ℂ) ∂(Q:Measure (X×ℝ))))) := by
  have hNumerator := (integrable_and_tendsto_crossoverReturnWeightedTest h hB f).2
  have hDenominator : Tendsto (fun n ↦ ∫ x : X×ℝ,(x.2:ℂ) ∂(P n:Measure (X×ℝ))) atTop
      (𝓝 (∫ x : X×ℝ,(x.2:ℂ) ∂(Q:Measure (X×ℝ)))) := by
    simpa only [BoundedContinuousFunction.const_apply,mul_one] using
      (integrable_and_tendsto_crossoverReturnWeightedTest h hB (BoundedContinuousFunction.const X (1:ℂ))).2
  exact hNumerator.div hDenominator hQ

end NHBandPoisson
