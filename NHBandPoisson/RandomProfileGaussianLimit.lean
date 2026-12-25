module

public import NHBandPoisson.GaussianCovarianceReadout
public import NHBandPoisson.CoordinateWeightedProfileReadout
public import NHBandPoisson.MatchingFibreObservationLaw

/-! The Gaussian approximation of a centered block vector passes through
random unit weight rows and retains the row overlaps in its covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def profileGaussianCovariance {J : Type*} [Fintype J] (K : Matrix I I ℝ) (hK : K.PosSemidef) (w : I → J → ℝ) :
    GaussianCovarianceCone I :=
  ⟨K ⊙ powerWeightGram w, hK.hadamard (posSemidef_powerWeightGram w)⟩

theorem measurable_profileGaussianCovariance {A J : Type*} [MeasurableSpace A] [Fintype J]
    (K : Matrix I I ℝ) (hK : K.PosSemidef) {w : A → I → J → ℝ} (hw : Measurable w) :
    Measurable (fun x ↦ profileGaussianCovariance K hK (w x)) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  change Measurable (fun x ↦ K i k * ∑ j, w x i j * w x k j)
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro j _
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hw)).mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hw))

set_option maxHeartbeats 2400000 in
theorem tendsto_coordinateWeightedProfileLaw_of_covariance
    {A B J : ℕ → Type*} {X : Type*} [∀ n, Fintype (J n)]
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (K : Matrix I I ℝ) (hK : K.PosSemidef)
    (U : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (U n)]
    {g : ∀ n, B n → EuclideanSpace ℝ I} (hg : ∀ n, Measurable (g n))
    (hLp : ∀ n i, MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2
      (observationLaw (U n) (hg n) : Measure (EuclideanSpace ℝ I)))
    (hMean : ∀ n i, (∫ x : EuclideanSpace ℝ I, x i ∂
      (observationLaw (U n) (hg n) : Measure (EuclideanSpace ℝ I))) = 0)
    (C : ℕ → ProbabilityMeasure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
    (hC₁ : ∀ n, (C n).map Prod.fst = observationLaw (U n) (hg n))
    (hC₂ : ∀ n, (C n).map Prod.snd =
      ⟨multivariateGaussian (0 : EuclideanSpace ℝ I) K, inferInstance⟩)
    (hMoment : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I,
      ‖x.1 - x.2‖ ^ 2 ∂(C n : Measure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))) atTop (𝓝 0))
    (P : ∀ n, ProbabilityMeasure (A n))
    {R : ∀ n, A n → X} (hR : ∀ n, Measurable (R n))
    {w : ∀ n, A n → I → J n → ℝ} (hw : ∀ n, Measurable (w n))
    (hNorm : ∀ n, ∀ᵐ a ∂(P n : Measure (A n)), ∀ i, (∑ j, (w n a i j) ^ 2) = 1)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone I)}
    (hWeak : Tendsto (fun n ↦ (P n).map (fun a ↦ (R n a, profileGaussianCovariance K hK (w n a))))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw ((P n : Measure (A n)).prod (Measure.pi fun _ : J n ↦ U n))
        (measurable_coordinateWeightedProfileReadout (hR n) (hw n) (hg n)))
      atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  let V := EuclideanSpace ℝ I
  let ν n := (C n : Measure (V × V))
  let κ n := Measure.pi (fun _ : J n ↦ ν n)
  let μ n := (P n : Measure (A n)).prod (κ n)
  let F n := coordinateWeightedProfileReadout (R n) (w n) (Prod.fst : V × V → V)
  let G n := coordinateWeightedProfileReadout (R n) (w n) (Prod.snd : V × V → V)
  let S n (a : A n) := (R n a, profileGaussianCovariance K hK (w n a))
  have hS n : Measurable (S n) := (hR n).prodMk (measurable_profileGaussianCovariance K hK (hw n))
  have h₁ n : MeasurePreserving (Prod.fst : V × V → V) (ν n)
      (observationLaw (U n) (hg n) : Measure V) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (hC₁ n)⟩
  have h₂ n : MeasurePreserving (Prod.snd : V × V → V) (ν n) (multivariateGaussian 0 K) :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure (hC₂ n)⟩
  have hF n : Measurable (F n) := measurable_coordinateWeightedProfileReadout (hR n) (hw n) measurable_fst
  have hG n : Measurable (G n) := measurable_coordinateWeightedProfileReadout (hR n) (hw n) measurable_snd
  have hGLaw n : observationLaw (μ n) (hG n) = gaussianCovarianceMarkedLaw ((P n).map (S n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    let D n (ax : A n × V) := sampleGaussianAtCovariance ((S n ax.1).2, ax.2)
    have hD n : Measurable (D n) := continuous_sampleGaussianAtCovariance.measurable.comp
      ((measurable_snd.comp ((hS n).comp measurable_fst)).prodMk measurable_snd)
    have hCompare : (μ n).map (G n) =
        ((P n : Measure (A n)).prod (stdGaussian V)).map (fun q ↦ (R n q.1, D n q)) := by
      apply map_prod_of_matching_fibre_laws _ _ _ (hR n) (hG n).snd (hD n)
      filter_upwards with a
      rw [show (fun z ↦ D n (a, z)) = (fun z ↦ sampleGaussianAtCovariance ((S n a).2, z)) from rfl,
        map_stdGaussian_sampleGaussianAtCovariance]
      have h := (coordinateWeightedProductSumLaw_of_measurePreserving (h₂ n) (w n a) measurable_id).trans
        (coordinateWeightedProductSumLaw_multivariateGaussian K hK (w n a))
      exact congrArg ProbabilityMeasure.toMeasure h
    rw [show ((observationLaw (μ n) (hG n) : ProbabilityMeasure (X × V)) : Measure (X × V)) = (μ n).map (G n) from rfl,
      hCompare]
    change ((P n : Measure (A n)).prod (stdGaussian V)).map (gaussianCovarianceReadout ∘ Prod.map (S n) id) =
      (((P n : Measure (A n)).map (S n)).prod (stdGaussian V)).map gaussianCovarianceReadout
    rw [← Measure.map_map continuous_gaussianCovarianceReadout.measurable ((hS n).prodMap measurable_id),
      ← Measure.map_prod_map _ _ (hS n) measurable_id, Measure.map_id]
  have hFLaw n : observationLaw (μ n) (hF n) =
      observationLaw ((P n : Measure (A n)).prod (Measure.pi fun _ : J n ↦ U n))
        (measurable_coordinateWeightedProfileReadout (hR n) (hw n)
          (hg n)) := by
    have hMP : MeasurePreserving (g n)
        (U n) (observationLaw (U n) (hg n) : Measure V) :=
      ⟨(hg n), rfl⟩
    apply ProbabilityMeasure.toMeasure_injective
    exact (map_coordinateWeightedProfileReadout_of_measurePreserving (P n : Measure (A n)) (h₁ n)
      (hR n) (hw n) measurable_id).trans
      (map_coordinateWeightedProfileReadout_of_measurePreserving (P n : Measure (A n)) hMP
        (hR n) (hw n) measurable_id).symm
  have hLimit : Tendsto (fun n ↦ observationLaw (μ n) (hG n)) atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
    simp only [hGLaw]
    exact (continuous_gaussianCovarianceMarkedLaw.tendsto Q).comp hWeak
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {x | ε < dist (G n x) (F n x)}) atTop (𝓝 0) := by
    have hScale : Tendsto (fun n ↦ (∫ x : V × V, ‖x.1 - x.2‖ ^ 2 ∂ν n) / ε ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ν, zero_div] using hMoment.div_const (ε ^ 2)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hScale
    obtain ⟨hD, hMean⟩ := centeredEuclideanLawCoupling_difference
      (Q := ⟨multivariateGaussian 0 K, inferInstance⟩) (h₁ n) (h₂ n)
      (hLp n) (memLp_multivariateGaussian_coordinate K) (hMean n) (integral_multivariateGaussian_coordinate K)
    have h := measureReal_coordinateWeightedProfileReadout_far_le (P n : Measure (A n)) (ν n)
      (hR n) (hw n) measurable_snd measurable_fst (hNorm n) hD hMean hε
    simpa only [G, F, μ, κ, norm_sub_rev] using h
  have h := tendsto_observationLaw_of_dist_tendsto_zero μ hG hF hLimit hClose
  simpa only [hFLaw] using h

end NHBandPoisson
