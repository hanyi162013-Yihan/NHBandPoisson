module

public import NHBandPoisson.WeightedGaussianSums
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Vector sums of independent observations may use different weights
for each coordinate. Their Gaussian approximation error in mean square
is uniform over all unit-length weight rows. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]

def coordinateWeightedProductSum (w : I → J → ℝ) (F : Ω → EuclideanSpace ℝ I) (u : J → Ω) :
    EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ weightedProductSum (w i) (fun x ↦ (F x) i) u)

theorem measurable_coordinateWeightedProductSum (w : I → J → ℝ) {F : Ω → EuclideanSpace ℝ I}
    (hF : Measurable F) : Measurable (coordinateWeightedProductSum w F) :=
  (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ measurable_weightedProductSum (w i)
      ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp hF))

def coordinateWeightedProductSumLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : I → J → ℝ) {F : Ω → EuclideanSpace ℝ I} (hF : Measurable F) :
    ProbabilityMeasure (EuclideanSpace ℝ I) :=
  observationLaw (Measure.pi fun _ : J ↦ μ) (measurable_coordinateWeightedProductSum w hF)

theorem coordinateWeightedProductSumLaw_of_measurePreserving {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : Ω → Ω'} (hR : MeasurePreserving R μ ν) (w : I → J → ℝ)
    {F : Ω' → EuclideanSpace ℝ I} (hF : Measurable F) :
    coordinateWeightedProductSumLaw μ w (hF.comp hR.measurable) =
      coordinateWeightedProductSumLaw ν w hF := by
  let T (u : J → Ω) (j : J) := R (u j)
  have hT : MeasurePreserving T (Measure.pi (fun _ : J ↦ μ)) (Measure.pi (fun _ : J ↦ ν)) :=
    measurePreserving_pi _ _ fun _ ↦ hR
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.pi (fun _ : J ↦ μ)).map (coordinateWeightedProductSum w F ∘ T) =
    (Measure.pi (fun _ : J ↦ ν)).map (coordinateWeightedProductSum w F)
  rw [← Measure.map_map (measurable_coordinateWeightedProductSum w hF) hT.measurable, hT.map_eq]

theorem dist_coordinateWeightedProductSum_sq (w : I → J → ℝ) (F G : Ω → EuclideanSpace ℝ I) (u : J → Ω) :
    dist (coordinateWeightedProductSum w F u) (coordinateWeightedProductSum w G u) ^ 2 =
      ∑ i, (weightedProductSum (w i) (fun x ↦ (F x) i - (G x) i) u) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change weightedProductSum (w i) (fun x ↦ (F x) i) u -
    weightedProductSum (w i) (fun x ↦ (G x) i) u = _
  simp only [weightedProductSum, mul_sub, Finset.sum_sub_distrib]

theorem integral_coordinateWeightedProductSum_dist_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : I → J → ℝ) (hw : ∀ i, (∑ j, (w i j) ^ 2) = 1)
    (F G : Ω → EuclideanSpace ℝ I)
    (hD : ∀ i, MemLp (fun x ↦ (F x) i - (G x) i) 2 μ)
    (hMean : ∀ i, (∫ x, (F x) i - (G x) i ∂μ) = 0) :
    (∫ u, dist (coordinateWeightedProductSum w F u) (coordinateWeightedProductSum w G u) ^ 2
      ∂Measure.pi (fun _ : J ↦ μ)) = ∫ x, ‖F x - G x‖ ^ 2 ∂μ := by
  let ν := Measure.pi (fun _ : J ↦ μ)
  let D (i : I) (x : Ω) := (F x) i - (G x) i
  let S i := weightedProductSum (w i) (D i)
  have hS i : MemLp (S i) 2 ν := memLp_weightedProductSum_two μ (w i) (hD i)
  have hSMean i : (∫ u, S i u ∂ν) = 0 := by
    rw [integral_weightedProductSum μ (w i) (hD i), hMean i, mul_zero]
  have hSSq i : (∫ u, (S i u) ^ 2 ∂ν) = ∫ x, (D i x) ^ 2 ∂μ := by
    have hVar := variance_weightedProductSum μ (w i) (hD i)
    change variance (S i) ν = (∑ j, (w i j) ^ 2) * variance (D i) μ at hVar
    rw [hw i, one_mul, variance_eq_sub (hS i), variance_eq_sub (hD i)] at hVar
    change (∫ u, (S i u) ^ 2 ∂ν) - (∫ u, S i u ∂ν) ^ 2 =
      (∫ x, (D i x) ^ 2 ∂μ) - (∫ x, D i x ∂μ) ^ 2 at hVar
    have hDMean : (∫ x, D i x ∂μ) = 0 := hMean i
    simpa only [hSMean i, hDMean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using hVar
  have hSum (u : J → Ω) :
      dist (coordinateWeightedProductSum w F u) (coordinateWeightedProductSum w G u) ^ 2 =
        ∑ i, (S i u) ^ 2 :=
    dist_coordinateWeightedProductSum_sq w F G u
  have hFSq (x : Ω) : ‖F x - G x‖ ^ 2 = ∑ i, (D i x) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  simp_rw [hSum, hFSq]
  rw [integral_finsetSum _ (fun i _ ↦ (memLp_two_iff_integrable_sq (hS i).aestronglyMeasurable).mp (hS i)),
    integral_finsetSum _ (fun i _ ↦ (memLp_two_iff_integrable_sq (hD i).aestronglyMeasurable).mp (hD i))]
  exact Finset.sum_congr rfl fun i _ ↦ hSSq i

theorem measureReal_coordinateWeightedProductSum_far_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : I → J → ℝ) (hw : ∀ i, (∑ j, (w i j) ^ 2) = 1)
    {F G : Ω → EuclideanSpace ℝ I}
    (hD : ∀ i, MemLp (fun x ↦ (F x) i - (G x) i) 2 μ)
    (hMean : ∀ i, (∫ x, (F x) i - (G x) i ∂μ) = 0) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : J ↦ μ)).real
      {u | ε < dist (coordinateWeightedProductSum w F u) (coordinateWeightedProductSum w G u)} ≤
      (∫ x, ‖F x - G x‖ ^ 2 ∂μ) / ε ^ 2 := by
  let ν := Measure.pi (fun _ : J ↦ μ)
  let D u := dist (coordinateWeightedProductSum w F u) (coordinateWeightedProductSum w G u) ^ 2
  have hD' : Integrable D ν := by
    rw [show D = _ from funext (dist_coordinateWeightedProductSum_sq w F G)]
    apply integrable_finsetSum
    intro i _
    have hM := memLp_weightedProductSum_two μ (w i) (hD i)
    exact (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mp hM
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (ae_of_all _ (fun u ↦ sq_nonneg (dist (coordinateWeightedProductSum w F u) (coordinateWeightedProductSum w G u))))
    hD' (ε ^ 2)
  have hSub : {u | ε < dist (coordinateWeightedProductSum w F u) (coordinateWeightedProductSum w G u)} ⊆
      {u | ε ^ 2 ≤ D u} := by
    intro u hu
    exact pow_le_pow_left₀ hε.le (le_of_lt hu) 2
  have hP : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ((le_div_iff₀ hP).mpr ?_)
  rw [mul_comm, ← integral_coordinateWeightedProductSum_dist_sq μ w hw F G hD hMean]
  exact hMarkov

end NHBandPoisson
