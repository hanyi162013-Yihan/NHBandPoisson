module

public import NHBandPoisson.OrderedRankGaussianMarkedLaw
public import Mathlib.MeasureTheory.Integral.Pi

/-! Integrals against the ordered marking law disintegrate over the
observed geometry and covariance array. Finite rank products factor
inside the covariance-dependent Gaussian fibre. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def orderedRankGaussianFibre (K : ℕ → GaussianCovarianceCone I) : Measure (ℕ → EuclideanSpace ℝ I) :=
  Measure.infinitePi (fun q ↦ multivariateGaussian (0 : EuclideanSpace ℝ I) (K q).val)

instance isProbabilityMeasure_orderedRankGaussianFibre (K : ℕ → GaussianCovarianceCone I) :
    IsProbabilityMeasure (orderedRankGaussianFibre K) := by
  unfold orderedRankGaussianFibre
  infer_instance

set_option maxHeartbeats 1600000 in
theorem integral_orderedRankGaussianMarkedLaw_eq_integral_fibre
    (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone I)))
    {f : X × (ℕ → EuclideanSpace ℝ I) → ℝ} (hf : Measurable f)
    (hInt : Integrable f (orderedRankGaussianMarkedLaw Q : Measure (X × (ℕ → EuclideanSpace ℝ I)))) :
    ∫ y, f y ∂(orderedRankGaussianMarkedLaw Q : Measure (X × (ℕ → EuclideanSpace ℝ I))) =
      ∫ a, (∫ z, f (a.1, z) ∂orderedRankGaussianFibre a.2) ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone I))) := by
  let V := EuclideanSpace ℝ I
  let S := X × (ℕ → GaussianCovarianceCone I)
  let μ : Measure S := Q
  let ν := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian V)
  let F := rankGaussianReadout (X := X) (G := ℕ) (I := I)
  have hF : Measurable F := continuous_rankGaussianReadout.measurable
  change ∫ y, f y ∂(μ.prod ν).map F = _
  change Integrable f ((μ.prod ν).map F) at hInt
  rw [integral_map hF.aemeasurable hf.aestronglyMeasurable]
  have hI : Integrable (fun p : S × (ℕ → V) ↦ f (F p)) (μ.prod ν) :=
    (integrable_map_measure hf.aestronglyMeasurable hF.aemeasurable).mp hInt
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards with a
  let R (z : ℕ → V) q := sampleGaussianAtCovariance (a.2 q, z q)
  have hR : Measurable R := Measurable.of_eval fun q ↦ continuous_sampleGaussianAtCovariance.measurable.comp
    (measurable_const.prodMk (measurable_pi_apply q))
  have hf' : Measurable (fun z : ℕ → V ↦ f (a.1, z)) := hf.comp (measurable_const.prodMk measurable_id)
  have hMap : ν.map R = orderedRankGaussianFibre a.2 := map_infiniteStandardGaussian_rankReadout a.2
  change ∫ z, f (a.1, R z) ∂ν = _
  rw [← integral_map hR.aemeasurable hf'.aestronglyMeasurable, hMap]

theorem integral_orderedRankGaussianFibre_prefix_prod (K : ℕ → GaussianCovarianceCone I)
    (N : ℕ) {f : ℕ → EuclideanSpace ℝ I → ℝ} (hf : ∀ q, Measurable (f q)) :
    ∫ z, (∏ q ∈ Finset.range N, f q (z q)) ∂orderedRankGaussianFibre K =
      ∏ q ∈ Finset.range N, ∫ x, f q x ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (K q).val := by
  let s := Finset.range N
  let G (z : (q : s) → EuclideanSpace ℝ I) := ∏ q : s, f q.val (z q)
  have hG : Measurable G := Finset.measurable_fun_prod _ fun q _ ↦ (hf q.val).comp (measurable_pi_apply q)
  have hRead (z : ℕ → EuclideanSpace ℝ I) : (∏ q ∈ s, f q (z q)) = G (s.restrict z) :=
    (Finset.prod_coe_sort s (fun q ↦ f q (z q))).symm
  calc
    _ = ∫ z, G (s.restrict z) ∂orderedRankGaussianFibre K := integral_congr_ae (ae_of_all _ hRead)
    _ = _ := ?_
  unfold orderedRankGaussianFibre
  rw [integral_restrict_infinitePi _ hG.aestronglyMeasurable]
  unfold G
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_coe_sort s (fun q ↦ ∫ x, f q x ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (K q).val)

end NHBandPoisson
