module

public import NHBandPoisson.ReciprocalEnergyLaplaceDeficit
public import NHBandPoisson.RareEventSurvivalLimit

/-! Centered reciprocal energies converge as a point process to the
Poisson process of exponential intensity. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal CompactlySupported Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

def centeredReciprocalEnergyCoordinateProcess (β C : ℝ) (W : ℕ) (x : Fin W → ℝ) :
    ExtremeCoordinateProcess :=
  finite (FiniteBorelObservation.ofAtoms (Finset.univ : Finset (Fin W))
    (fun j ↦ β/x j-Real.log (C*(W:ℝ))))

theorem measurable_centeredReciprocalEnergyCoordinateProcess (β C : ℝ) (W : ℕ) :
    Measurable (centeredReciprocalEnergyCoordinateProcess β C W) :=
  (continuous_finite_ofAtoms _).measurable.comp
    (Measurable.of_eval fun j ↦ (measurable_const.div (measurable_pi_apply j)).sub measurable_const)

def centeredReciprocalEnergyCoordinateProcessLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β C : ℝ) (W : ℕ) : ProbabilityMeasure ExtremeCoordinateProcess :=
  observationLaw (Measure.pi (fun _ : Fin W ↦ μ))
    (measurable_centeredReciprocalEnergyCoordinateProcess β C W)

private def reciprocalEnergyExponentialTest (β C : ℝ) (W : ℕ) (f : CompactLaplaceTest ℝ) (x : ℝ) : ℝ :=
  Real.exp (-f.val (β/x-Real.log (C*(W:ℝ))))

private theorem integrable_reciprocalEnergyExponentialTest (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β C : ℝ) (W : ℕ) (f : CompactLaplaceTest ℝ) :
    Integrable (reciprocalEnergyExponentialTest β C W f) μ := by
  have h : Measurable (fun x : ℝ ↦ β/x-Real.log (C*(W:ℝ))) :=
    (measurable_const.div measurable_id).sub measurable_const
  apply Integrable.of_bound ((f.val.continuous.measurable.comp h).neg.exp).aestronglyMeasurable 1
  exact ae_of_all _ fun x ↦ by
    change ‖Real.exp (-f.val (β/x-Real.log (C*(W:ℝ))))‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property _))

def reciprocalEnergyLaplaceDeficit (μ : Measure ℝ) (β C : ℝ) (W : ℕ) (f : CompactLaplaceTest ℝ) : ℝ :=
  ∫ x, 1-Real.exp (-f.val (β/x-Real.log (C*(W:ℝ)))) ∂μ

theorem reciprocalEnergyLaplaceDeficit_mem_unitInterval {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (β C : ℝ) (W : ℕ) (f : CompactLaplaceTest ℝ) :
    reciprocalEnergyLaplaceDeficit μ β C W f ∈ Icc (0:ℝ) 1 := by
  let H := reciprocalEnergyExponentialTest β C W f
  have hHi (x : ℝ) : H x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property _))
  have hLo (x : ℝ) : 0 ≤ H x := (Real.exp_pos _).le
  have hI : Integrable (fun x ↦ 1-H x) μ :=
    (integrable_const 1).sub (integrable_reciprocalEnergyExponentialTest μ β C W f)
  change (∫ x, 1-H x ∂μ) ∈ Icc (0:ℝ) 1
  exact ⟨integral_nonneg fun x ↦ sub_nonneg.mpr (hHi x),
    (integral_mono hI (integrable_const 1) (fun x ↦ sub_le_self _ (hLo x))).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])⟩

set_option maxHeartbeats 4600000 in
theorem integral_centeredReciprocalEnergyCoordinateProcess_laplace {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (β C : ℝ) (W : ℕ) (f : CompactLaplaceTest ℝ) :
    (∫ p, (laplace p f : ℝ) ∂(centeredReciprocalEnergyCoordinateProcessLaw μ β C W : Measure ExtremeCoordinateProcess)) =
      (1-reciprocalEnergyLaplaceDeficit μ β C W f)^W := by
  let P := Measure.pi (fun _ : Fin W ↦ μ)
  let Y := centeredReciprocalEnergyCoordinateProcess β C W
  let H := reciprocalEnergyExponentialTest β C W f
  have hLap : Continuous (fun p : ExtremeCoordinateProcess ↦ (laplace p f : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  change (∫ p, (laplace p f : ℝ) ∂P.map Y) = _
  rw [integral_map (measurable_centeredReciprocalEnergyCoordinateProcess β C W).aemeasurable hLap.aestronglyMeasurable]
  have hEq (x : Fin W → ℝ) : (laplace (Y x) f : ℝ) = ∏ j : Fin W, H (x j) := by
    change Real.exp (-testIntegral f.val (Y x)) = _
    rw [show Y = centeredReciprocalEnergyCoordinateProcess β C W from rfl,
      centeredReciprocalEnergyCoordinateProcess,testIntegral_finite_ofAtoms,← Finset.sum_neg_distrib,Real.exp_sum]
    rfl
  change (∫ x : Fin W → ℝ, (laplace (Y x) f : ℝ) ∂P) = _
  simp_rw [hEq]
  change (∫ x : Fin W → ℝ, ∏ j, H (x j) ∂Measure.pi (fun _ : Fin W ↦ μ)) = _
  rw [integral_fintype_prod_eq_prod (f:=fun _ : Fin W ↦ H),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  have he : reciprocalEnergyLaplaceDeficit μ β C W f = ∫ x, 1-H x ∂μ := rfl
  rw [he,integral_sub (integrable_const 1) (integrable_reciprocalEnergyExponentialTest μ β C W f),
    integral_const,probReal_univ,one_smul,sub_sub_cancel]

theorem tendsto_centeredReciprocalEnergyCoordinateProcessLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 < C) (hZero : cdf μ 0 = 0)
    (hInv : Tendsto (fun u : ℝ ↦ β/realProbabilityQuantile μ u+Real.log u)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.log C))) :
    Tendsto (centeredReciprocalEnergyCoordinateProcessLaw μ β C) atTop (𝓝 extremeCoordinatePoissonLaw) := by
  apply LocallyFiniteBorelObservation.tendsto_of_laplace extremeCoordinatePoissonLaw_innerRegular
  intro f
  rw [integral_extremeCoordinatePoissonLaw_laplace]
  let A := ∫ y : ℝ, (1-Real.exp (-f.val y))*Real.exp (-y)
  let p (W : ℕ) := reciprocalEnergyLaplaceDeficit μ β C W f
  have hA : 0 ≤ A := integral_nonneg fun y ↦
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property y))))
      (Real.exp_pos _).le
  have h := tendsto_survival_pow_of_tendsto_mul hA
    (Eventually.of_forall fun W ↦ reciprocalEnergyLaplaceDeficit_mem_unitInterval β C W f)
    (tendsto_mul_integral_reciprocal_laplaceDeficit hβ hC hZero hInv f)
  refine h.congr fun W ↦ ?_
  exact (integral_centeredReciprocalEnergyCoordinateProcess_laplace β C W f).symm

end NHBandPoisson
