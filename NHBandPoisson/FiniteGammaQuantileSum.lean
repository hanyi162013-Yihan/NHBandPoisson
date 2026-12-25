module

public import NHBandPoisson.UniformGammaSeriesSample
public import NHBandPoisson.FiniteIndependentRealSumWithShift

/-! A finite independent gamma family can be sampled from a common
product of uniform levels even when the shapes and scales vary measurably. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

def uniformUnitLevelProductMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ uniformUnitLevelMeasure)

instance isProbabilityMeasure_uniformUnitLevelProductMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (uniformUnitLevelProductMeasure ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι ↦ uniformUnitLevelMeasure))

def finiteGammaSumWithShiftLaw (s : ℝ) (a θ : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hθ : ∀ i, 0 < θ i) : ProbabilityMeasure ℝ :=
  finiteIndependentRealSumWithShiftLaw s (fun i ↦ gammaProbabilityMeasure (a i) (θ i) (ha i) (hθ i))

theorem integrable_id_and_mean_finiteGammaSumWithShiftLaw (s : ℝ) (a θ : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hθ : ∀ i, 0 < θ i) :
    let P := (finiteGammaSumWithShiftLaw s a θ ha hθ : Measure ℝ)
    Integrable id P ∧ (∫ x, x ∂P) = s+∑ i, a i*θ i := by
  let P (i : ι) := gammaProbabilityMeasure (a i) (θ i) (ha i) (hθ i)
  obtain ⟨hI,hM⟩ := integrable_id_and_mean_finiteIndependentRealSumWithShiftLaw s P
    (fun i ↦ integrable_id_gammaProbabilityMeasure (ha i) (hθ i))
  have h (i : ι) : (∫ x, x ∂(P i : Measure ℝ)) = a i*θ i :=
    integral_id_gammaProbabilityMeasure (ha i) (hθ i)
  simp_rw [h] at hM
  exact ⟨hI,hM⟩

theorem integral_exp_neg_mul_finiteGammaSumWithShiftLaw (s : ℝ) (a θ : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hθ : ∀ i, 0 < θ i) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, Real.exp (-u*x) ∂(finiteGammaSumWithShiftLaw s a θ ha hθ : Measure ℝ)) =
      Real.exp (-u*s)*(∏ i, Real.exp (-(a i)*Real.log (1+u*θ i))) := by
  unfold finiteGammaSumWithShiftLaw
  rw [integral_exp_neg_mul_finiteIndependentRealSumWithShiftLaw]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact integral_exp_neg_mul_realShapeGamma_scale (ha i) (hθ i) hu

def gammaFiniteSumSample (a θ : ι → ℝ) (ω : ι → ℝ) : ℝ :=
  ∑ i, gammaQuantileSample (a i) (θ i) (ω i)

theorem gammaFiniteSumSample_nonneg (a θ : ι → ℝ) (ha : ∀ i, 0 < a i) (hθ : ∀ i, 0 < θ i)
    (ω : ι → ℝ) : 0 ≤ gammaFiniteSumSample a θ ω :=
  Finset.sum_nonneg (fun i _ ↦ gammaQuantileSample_nonneg (ha i) (hθ i) (ω i))

theorem measurable_gammaFiniteSumSample (a θ : ι → ℝ) : Measurable (gammaFiniteSumSample a θ) :=
  Finset.measurable_fun_sum Finset.univ fun i _ ↦
    measurable_gammaQuantileSample.comp (measurable_pi_apply i)

set_option maxHeartbeats 2800000 in
theorem measurable_parametric_gammaFiniteSumSample {Λ : Type*} [MeasurableSpace Λ]
    {a θ : ι → Λ → ℝ} (ha : ∀ i, Measurable (a i)) (hθ : ∀ i, Measurable (θ i))
    (ha₀ : ∀ i l, 0 < a i l) (hθ₀ : ∀ i l, 0 < θ i l) :
    Measurable (fun p : Λ × (ι → ℝ) ↦ gammaFiniteSumSample (fun i ↦ a i p.1) (fun i ↦ θ i p.1) p.2) := by
  let G (i : ι) (p : Λ × (ι → ℝ)) := gammaQuantileSample (a i p.1) (θ i p.1) (p.2 i)
  change Measurable (fun p ↦ ∑ i, G i p)
  apply Finset.measurable_fun_sum
  intro i _
  let T (p : Λ × (ι → ℝ)) := (p.1,p.2 i)
  let F (p : Λ × ℝ) := gammaQuantileSample (a i p.1) (θ i p.1) p.2
  have hF : Measurable F :=
    measurable_parametric_gammaQuantileSample (a:=a i) (θ:=θ i) (ha i) (hθ i) (ha₀ i) (hθ₀ i)
  have hT : Measurable T := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  change Measurable (F ∘ T)
  exact hF.comp hT

theorem map_gammaFiniteSumSample_uniformUnitLevelProductMeasure (s : ℝ) (a θ : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hθ : ∀ i, 0 < θ i) :
    (uniformUnitLevelProductMeasure ι).map (fun ω ↦ s+gammaFiniteSumSample a θ ω) =
      (finiteGammaSumWithShiftLaw s a θ ha hθ : Measure ℝ) := by
  let q (i : ι) := gammaQuantileSample (a i) (θ i)
  let T (p : ι → ℝ) (i : ι) := q i (p i)
  let P (i : ι) := (gammaProbabilityMeasure (a i) (θ i) (ha i) (hθ i) : Measure ℝ)
  let F (p : ι → ℝ) := s+∑ i, p i
  have hq (i : ι) : Measurable (q i) := measurable_gammaQuantileSample
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro i
    change Measurable (q i ∘ (fun x : ι → ℝ ↦ x i))
    exact (hq i).comp (measurable_pi_apply i)
  have hF : Measurable F := (Finset.measurable_fun_sum Finset.univ
    (fun i _ ↦ measurable_pi_apply i)).const_add _
  have he (i : ι) : uniformUnitLevelMeasure.map (q i) = P i :=
    map_gammaQuantileSample_uniformUnitLevelMeasure (ha i) (hθ i)
  have hSF (i : ι) : SigmaFinite (uniformUnitLevelMeasure.map (q i)) := by rw [he]; infer_instance
  letI : ∀ i, SigmaFinite (uniformUnitLevelMeasure.map (q i)) := hSF
  have hEq : (uniformUnitLevelProductMeasure ι).map T = Measure.pi P := by
    unfold uniformUnitLevelProductMeasure T
    rw [Measure.pi_map_pi (μ:=fun _ ↦ uniformUnitLevelMeasure) (f:=q) (fun i ↦ (hq i).aemeasurable)]
    simp_rw [he]
  change (uniformUnitLevelProductMeasure ι).map (F ∘ T) = (Measure.pi P).map F
  rw [← Measure.map_map hF hT,hEq]

end NHBandPoisson
