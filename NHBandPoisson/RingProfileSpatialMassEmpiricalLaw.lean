module

public import NHBandPoisson.CriticalRingProfileSpatialMassIncrementTests

/-! The finite empirical measure and its profile-dependent Gaussian
limit have explicit integral formulas. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)
local notation "Y" => unitInterval × ℝ

def ringProfileSpatialMassIncrementEmpiricalLaw (k : ℕ) (W : ℝ) (f : Path) : ProbabilityMeasure Y :=
  empiricalObservationLaw (fun j ↦
    let a := Fin.ofNat (k+1) j
    (quadraticRingSiteTime a,Real.sqrt W*(f (quadraticRingSiteTime (finRotate (k+1) a))-
      f (quadraticRingSiteTime a)))) k

theorem integral_ringProfileSpatialMassIncrementEmpiricalLaw (k : ℕ) (W : ℝ)
    (f : Path) (H : Y → ℝ) :
    (∫ p, H p ∂(ringProfileSpatialMassIncrementEmpiricalLaw k W f : Measure Y)) =
      ringProfileSpatialMassIncrementTest k W H f := by
  unfold ringProfileSpatialMassIncrementEmpiricalLaw ringProfileSpatialMassIncrementTest
  rw [integral_empiricalObservationLaw,← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : Fin.ofNat (k+1) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [hj]

theorem integrable_sq_ringProfileSpatialMassIncrementEmpiricalLaw (k : ℕ) (W : ℝ) (f : Path) :
    Integrable (fun p : Y ↦ p.2^2) (ringProfileSpatialMassIncrementEmpiricalLaw k W f : Measure Y) := by
  unfold ringProfileSpatialMassIncrementEmpiricalLaw empiricalObservationLaw
  exact (integrable_finsetSum_measure.mpr fun _ _ ↦ integrable_dirac enorm_lt_top).smul_measure
    (by simp)

theorem integral_sq_ringProfileSpatialMassIncrementEmpiricalLaw (k : ℕ) (W : ℝ) (f : Path) :
    (∫ p, p.2^2 ∂(ringProfileSpatialMassIncrementEmpiricalLaw k W f : Measure Y)) =
      ringProfileSpatialMassIncrementEnergy k W 1 f := by
  rw [integral_ringProfileSpatialMassIncrementEmpiricalLaw]
  simp only [ringProfileSpatialMassIncrementTest,ringProfileSpatialMassIncrementEnergy,
    ContinuousMap.one_apply,one_mul]

theorem continuous_ringProfileSpatialMassIncrementEmpiricalLaw (k : ℕ) (W : ℝ) :
    Continuous (ringProfileSpatialMassIncrementEmpiricalLaw k W) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro H
  simpa only [integral_ringProfileSpatialMassIncrementEmpiricalLaw] using
    continuous_ringProfileSpatialMassIncrementTest k W H.continuous

def ringProfileSpatialGaussianMassPoint (f : Path) (p : ℝ × ℝ) : Y :=
  let t : unitInterval := projIcc 0 1 zero_le_one p.1
  (t,f t*p.2)

theorem continuous_ringProfileSpatialGaussianMassPoint (f : Path) :
    Continuous (ringProfileSpatialGaussianMassPoint f) := by
  let T : ℝ × ℝ → unitInterval := (projIcc 0 1 zero_le_one) ∘ Prod.fst
  have hT : Continuous T := continuous_projIcc.comp continuous_fst
  exact hT.prodMk ((f.continuous.comp hT).mul continuous_snd)

def ringProfileSpatialGaussianMassLaw (f : Path) : ProbabilityMeasure Y :=
  (ProbabilityMeasure.prod (⟨unitIntervalUniformReal,inferInstance⟩ : ProbabilityMeasure ℝ)
    (centeredGaussianProbability nearOriginRingMicroscopicVariance.toNNReal)).map
    (ringProfileSpatialGaussianMassPoint f)

theorem integral_ringProfileSpatialGaussianMassLaw (f : Path) {H : Y → ℝ} (hH : Continuous H)
    {B : ℝ} (hB : ∀ p, |H p| ≤ B) :
    (∫ p, H p ∂(ringProfileSpatialGaussianMassLaw f : Measure Y)) = ringSpatialGaussianMassLimit hH hB f := by
  let γ := gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
  let T := ringProfileSpatialGaussianMassPoint f
  let F := H ∘ T
  have hT : Continuous T := continuous_ringProfileSpatialGaussianMassPoint f
  have hI : Integrable F (unitIntervalUniformReal.prod γ) :=
    integrable_of_measurable_abs_le (hH.comp hT).measurable (fun _ ↦ hB _)
  change (∫ p, H p ∂(unitIntervalUniformReal.prod γ).map T) = _
  rw [integral_map hT.measurable.aemeasurable hH.measurable.aestronglyMeasurable]
  change (∫ p, F p ∂unitIntervalUniformReal.prod γ) = _
  rw [integral_prod F hI,ringSpatialGaussianMassLimit,unitIntervalPathMean_eq_integral]
  rfl

theorem continuous_ringProfileSpatialGaussianMassLaw : Continuous ringProfileSpatialGaussianMassLaw := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro H
  rw [continuous_iff_continuousAt]
  intro f
  let γ := gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
  let μ := unitIntervalUniformReal.prod γ
  let F (g : Path) (p : ℝ × ℝ) := H (ringProfileSpatialGaussianMassPoint g p)
  have hF (g : Path) : Measurable (F g) := H.continuous.measurable.comp
    (continuous_ringProfileSpatialGaussianMassPoint g).measurable
  have hPt (p : ℝ × ℝ) : Continuous (fun g : Path ↦ F g p) := by
    let t := projIcc 0 1 zero_le_one p.1
    exact H.continuous.comp (continuous_const.prodMk ((continuous_eval_const t).mul_const p.2))
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ ↦ ‖H‖)
    (Eventually.of_forall fun g ↦ (hF g).aestronglyMeasurable)
    (Eventually.of_forall fun g ↦ ae_of_all _ fun p ↦ H.norm_coe_le_norm _)
    (integrable_const _) (ae_of_all _ fun p ↦ (hPt p).tendsto f)
  have hMap (g : Path) : (∫ p, H p ∂(ringProfileSpatialGaussianMassLaw g : Measure Y)) =
      ∫ p, F g p ∂μ :=
    integral_map (continuous_ringProfileSpatialGaussianMassPoint g).measurable.aemeasurable
      H.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun g ↦ ∫ p, H p ∂(ringProfileSpatialGaussianMassLaw g : Measure Y)) (𝓝 f) (𝓝 _)
  simpa only [hMap] using h

end NHBandPoisson
