module

public import NHBandPoisson.GammaQuantileParameterMeasurability
public import NHBandPoisson.IndependentGammaSeriesLaplace

/-! Independent uniform levels provide a common measurable source
for positive gamma series with varying shapes and scales. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

def gammaQuantileSample (a θ u : ℝ) : ℝ :=
  realProbabilityQuantile (gammaMeasure a θ⁻¹) u

theorem measurable_gammaQuantileSample {a θ : ℝ} :
    Measurable (gammaQuantileSample a θ) :=
  measurable_realProbabilityQuantile _

set_option maxHeartbeats 2400000 in
theorem measurable_parametric_gammaQuantileSample {Λ : Type*} [MeasurableSpace Λ]
    {a θ : Λ → ℝ} (ha : Measurable a) (hθ : Measurable θ)
    (ha₀ : ∀ l, 0 < a l) (hθ₀ : ∀ l, 0 < θ l) :
    Measurable (fun p : Λ × ℝ ↦ gammaQuantileSample (a p.1) (θ p.1) p.2) :=
  measurable_parametric_gammaQuantile (a:=a) (r:=fun l ↦ (θ l)⁻¹)
    ha hθ.inv ha₀ (fun l ↦ inv_pos.mpr (hθ₀ l))

theorem gammaQuantileSample_nonneg {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (u : ℝ) :
    0 ≤ gammaQuantileSample a θ u := by
  let P := gammaMeasure a θ⁻¹
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hθ)
  have hP : ∀ᵐ x ∂P, 0 ≤ x := ae_realShapeGamma_nonneg _ _
  by_cases hu : u ∈ Ioo (0:ℝ) 1
  · by_contra! h
    let x := realProbabilityQuantile P u
    have hx : x < 0 := h
    have h₀ : P (Iic x) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      exact hP.mono fun _ hy ↦ not_le_of_gt (hx.trans_le hy)
    have h' : u ≤ cdf P x := (realProbabilityQuantile_le_iff P hu).mp le_rfl
    rw [cdf_eq_real,measureReal_def,h₀,ENNReal.toReal_zero] at h'
    exact hu.1.not_ge h'
  · exact (ite_eq_right hu).ge

theorem map_gammaQuantileSample_uniformUnitLevelMeasure {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    uniformUnitLevelMeasure.map (gammaQuantileSample a θ) = (gammaProbabilityMeasure a θ ha hθ : Measure ℝ) := by
  haveI : IsProbabilityMeasure (gammaMeasure a θ⁻¹) := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hθ)
  exact map_realProbabilityQuantile_uniformUnitLevelMeasure _

def uniformUnitLevelSeriesMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformUnitLevelMeasure

instance isProbabilityMeasure_uniformUnitLevelSeriesMeasure :
    IsProbabilityMeasure uniformUnitLevelSeriesMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ uniformUnitLevelMeasure))

def gammaSeriesSample (a θ : ℕ → ℝ) (ω : ℕ → ℝ) : ℝ :=
  nonnegativeSeriesSample (fun k ↦ gammaQuantileSample (a k) (θ k) (ω k))

theorem measurable_gammaSeriesSample (a θ : ℕ → ℝ) : Measurable (gammaSeriesSample a θ) :=
  measurable_nonnegativeSeriesSample.comp (measurable_pi_iff.mpr fun k ↦
    measurable_gammaQuantileSample.comp (measurable_pi_apply k))

set_option maxHeartbeats 2400000 in
theorem measurable_parametric_gammaSeriesSample {Λ : Type*} [MeasurableSpace Λ]
    {a θ : ℕ → Λ → ℝ} (ha : ∀ k, Measurable (a k)) (hθ : ∀ k, Measurable (θ k))
    (ha₀ : ∀ k l, 0 < a k l) (hθ₀ : ∀ k l, 0 < θ k l) :
    Measurable (fun p : Λ × (ℕ → ℝ) ↦ gammaSeriesSample (fun k ↦ a k p.1) (fun k ↦ θ k p.1) p.2) := by
  change Measurable (nonnegativeSeriesSample ∘
    (fun (p : Λ × (ℕ → ℝ)) (k : ℕ) ↦ gammaQuantileSample (a k p.1) (θ k p.1) (p.2 k)))
  apply measurable_nonnegativeSeriesSample.comp
  apply measurable_pi_iff.mpr
  intro k
  let F (p : Λ × ℝ) := gammaQuantileSample (a k p.1) (θ k p.1) p.2
  let T (p : Λ × (ℕ → ℝ)) := (p.1,p.2 k)
  have hF : Measurable F :=
    measurable_parametric_gammaQuantileSample (a:=a k) (θ:=θ k) (ha k) (hθ k) (ha₀ k) (hθ₀ k)
  have hEval : Measurable (fun ω : ℕ → ℝ ↦ ω k) := measurable_pi_apply k
  have hT : Measurable T := measurable_fst.prodMk (hEval.comp measurable_snd)
  change Measurable (F ∘ T)
  exact hF.comp hT

theorem map_gammaSeriesSample_uniformUnitLevelSeriesMeasure (a θ : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (hθ : ∀ k, 0 < θ k) :
    uniformUnitLevelSeriesMeasure.map (gammaSeriesSample a θ) =
      (independentGammaSeriesLaw a θ ha hθ : Measure ℝ) := by
  let X (ω : ℕ → ℝ) (k : ℕ) := gammaQuantileSample (a k) (θ k) (ω k)
  have hX : Measurable X := measurable_pi_iff.mpr fun k ↦ measurable_gammaQuantileSample.comp (measurable_pi_apply k)
  change uniformUnitLevelSeriesMeasure.map (nonnegativeSeriesSample ∘ X) = _
  rw [← Measure.map_map measurable_nonnegativeSeriesSample hX]
  unfold uniformUnitLevelSeriesMeasure X
  rw [Measure.infinitePi_map_pi _ (fun k ↦ measurable_gammaQuantileSample)]
  simp_rw [map_gammaQuantileSample_uniformUnitLevelMeasure (ha _) (hθ _)]
  rfl

end NHBandPoisson
