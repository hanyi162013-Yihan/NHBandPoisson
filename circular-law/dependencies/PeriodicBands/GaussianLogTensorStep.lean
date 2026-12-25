module

public import PeriodicBands.GaussianLogGapBounds
public import PeriodicBands.GaussianSliceLogMoments
public import PeriodicBands.UniformSectionSquareMoment
public import PeriodicBands.SectionNonnegativeIntegral
public import PeriodicBands.SquareMomentAddScale
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # One actual independent Gaussian coefficient-tensor evaluation preserves the finite-group log budgets -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem gaussian_log_tensor_evaluation_step {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → EuclideanSpace ℂ κ) (Q : Ω → EuclideanSpace ℂ (Option ι × κ))
    (hP : Measurable P) (hQ : Measurable Q)
    (T : Ω × EuclideanSpace ℝ ι → Ω)
    (hMP : MeasurePreserving T (μ.prod (stdGaussian (EuclideanSpace ℝ ι))) μ)
    (hEval : ∀ p, P (T p) = gaussianSliceEvaluation (Q p.1) p.2)
    {s : ℕ} (hOld : GaussianLogGapBounds μ Q s) : GaussianLogGapBounds μ P (s + 1) := by
  let ν := stdGaussian (EuclideanSpace ℝ ι)
  let EP := ∫ x, ‖P x‖ ^ 2 ∂μ
  let EQ := ∫ x, ‖Q x‖ ^ 2 ∂μ
  have hJointEnergy := nonnegative_section_integral_identity μ ν (fun p => ‖P (T p)‖ ^ 2)
    ((hP.norm.pow_const 2).comp hMP.measurable) (fun p => sq_nonneg _)
    (fun x => ‖Q x‖ ^ 2) hOld.energy_integrable
    (fun x => by simpa only [hEval] using (gaussian_slice_second_moment (Q x)).1)
    (fun x => by simpa only [hEval] using (gaussian_slice_second_moment (Q x)).2)
  have hEnergyInt : Integrable (fun x => ‖P x‖ ^ 2) μ :=
    (hMP.integrable_comp (hP.norm.pow_const 2).aestronglyMeasurable).mp hJointEnergy.1
  have hEP : EP = EQ := by
    calc
      EP = ∫ p, ‖P (T p)‖ ^ 2 ∂μ.prod ν :=
        (EllipticLaw.integral_comp_measurePreserving hMP (g := fun x => ‖P x‖ ^ 2)
          (hP.norm.pow_const 2).aestronglyMeasurable).symm
      _ = EQ := hJointEnergy.2
  let D : Ω × EuclideanSpace ℝ ι → ℝ := fun p => Real.log ‖P (T p)‖ - Real.log ‖Q p.1‖
  have hDm : Measurable D :=
    ((hP.comp hMP.measurable).norm.log).sub ((hQ.comp measurable_fst).norm.log)
  have hDEval : D = (fun p : Ω × EuclideanSpace ℝ ι => gaussianSliceLogIncrement (Q p.1) p.2) := by
    funext p
    dsimp only [D, gaussianSliceLogIncrement]
    rw [hEval p]
  have hD := uniform_section_square_moment μ ν D hDm
    (K := gaussianLogSquareCost)
    (fun x => by
      rw [hDEval]
      exact (gaussian_slice_log_increment_moments (Q x)).2.1)
    (fun x => by
      rw [hDEval]
      exact (gaussian_slice_log_increment_moments (Q x)).2.2.2.2)
  have hLogFun : (fun p : Ω × EuclideanSpace ℝ ι => Real.log ‖P (T p)‖) =
      (fun p => D p + Real.log ‖Q p.1‖) := by
    funext p
    dsimp only [D]
    ring
  have hQFirst : Integrable (fun p : Ω × EuclideanSpace ℝ ι => Real.log ‖Q p.1‖) (μ.prod ν) :=
    hOld.log_integrable.comp_fst ν
  have hLogJoint : Integrable (fun p : Ω × EuclideanSpace ℝ ι => Real.log ‖P (T p)‖) (μ.prod ν) := by
    rw [hLogFun]
    exact hD.1.add hQFirst
  have hLogInt : Integrable (fun x => Real.log ‖P x‖) μ :=
    (hMP.integrable_comp hP.norm.log.aestronglyMeasurable).mp hLogJoint
  have hMeanP : (∫ x, Real.log ‖P x‖ ∂μ) =
      (∫ p, D p ∂μ.prod ν) + ∫ x, Real.log ‖Q x‖ ∂μ := by
    calc
      _ = ∫ p, Real.log ‖P (T p)‖ ∂μ.prod ν :=
        (EllipticLaw.integral_comp_measurePreserving hMP (g := fun x => Real.log ‖P x‖)
          hP.norm.log.aestronglyMeasurable).symm
      _ = ∫ p, D p + Real.log ‖Q p.1‖ ∂μ.prod ν := by rw [hLogFun]
      _ = (∫ p, D p ∂μ.prod ν) + ∫ p, Real.log ‖Q p.1‖ ∂μ.prod ν :=
        integral_add hD.1 hQFirst
      _ = _ := by
        rw [EllipticLaw.integral_comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := ν))
          (g := fun x => Real.log ‖Q x‖) hQ.norm.log.aestronglyMeasurable]
  have hDLower : -gaussianLogMeanCost ≤ ∫ p, D p ∂μ.prod ν := by
    rw [integral_prod _ hD.1]
    have h := integral_mono (integrable_const (-gaussianLogMeanCost)) hD.1.integral_prod_left
      (fun x => by
        rw [hDEval]
        exact (gaussian_slice_log_increment_moments (Q x)).2.2.1)
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hDUpper : (∫ p, D p ∂μ.prod ν) ≤ 0 := by
    rw [integral_prod _ hD.1]
    exact integral_nonpos (fun x => by
      rw [hDEval]
      exact (gaussian_slice_log_increment_moments (Q x)).2.2.2.1)
  let qDev := fun x => Real.log ‖Q x‖ - (1 / 2) * Real.log EQ
  have hQDevM : Measurable qDev := hQ.norm.log.sub measurable_const
  have hQDevSq : Integrable (fun x => qDev x ^ 2) μ := hOld.deviation_square_integrable
  have hQDevSqJoint : Integrable (fun p : Ω × EuclideanSpace ℝ ι => qDev p.1 ^ 2) (μ.prod ν) :=
    hQDevSq.comp_fst ν
  have hQDevBudget : (∫ p : Ω × EuclideanSpace ℝ ι, qDev p.1 ^ 2 ∂μ.prod ν) ≤
      gaussianLogSquareCost * (s : ℝ) ^ 2 := by
    rw [EllipticLaw.integral_comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := ν))
      (g := fun x => qDev x ^ 2) (hQDevM.pow_const 2).aestronglyMeasurable]
    exact hOld.deviation_square_mean
  have hSum := square_moment_add_scaled_budget (μ.prod ν) D (fun p => qDev p.1)
    hDm.aestronglyMeasurable (hQDevM.comp measurable_fst).aestronglyMeasurable hD.2.1 hQDevSqJoint
    (K := gaussianLogSquareCost) (s := (s : ℝ)) (by unfold gaussianLogSquareCost; positivity)
    (Nat.cast_nonneg _) hD.2.2 hQDevBudget
  have hDevFun : (fun p : Ω × EuclideanSpace ℝ ι =>
      (Real.log ‖P (T p)‖ - (1 / 2) * Real.log EP) ^ 2) = (fun p => (D p + qDev p.1) ^ 2) := by
    funext p
    rw [hEP, congrFun hLogFun p]
    dsimp only [qDev]
    ring
  have hDevJoint : Integrable (fun p : Ω × EuclideanSpace ℝ ι =>
      (Real.log ‖P (T p)‖ - (1 / 2) * Real.log EP) ^ 2) (μ.prod ν) := by
    rw [hDevFun]
    exact hSum.1
  have hDevInt : Integrable (fun x => (Real.log ‖P x‖ - (1 / 2) * Real.log EP) ^ 2) μ :=
    (hMP.integrable_comp ((hP.norm.log.sub measurable_const).pow_const 2).aestronglyMeasurable).mp hDevJoint
  refine ⟨hEnergyInt, hLogInt, hDevInt, ?_, ?_, ?_⟩
  · change (1 / 2) * Real.log EP - gaussianLogMeanCost * ((s + 1 : ℕ) : ℝ) ≤ _
    rw [hEP, hMeanP, Nat.cast_add, Nat.cast_one]
    have hOldLower : (1 / 2) * Real.log EQ - gaussianLogMeanCost * (s : ℝ) ≤
        ∫ x, Real.log ‖Q x‖ ∂μ := hOld.mean_lower
    nlinarith
  · change (∫ x, Real.log ‖P x‖ ∂μ) ≤ (1 / 2) * Real.log EP
    rw [hEP, hMeanP]
    have hOldUpper : (∫ x, Real.log ‖Q x‖ ∂μ) ≤ (1 / 2) * Real.log EQ := hOld.mean_upper
    linarith
  · change (∫ x, (Real.log ‖P x‖ - (1 / 2) * Real.log EP) ^ 2 ∂μ) ≤
      gaussianLogSquareCost * ((s + 1 : ℕ) : ℝ) ^ 2
    rw [← EllipticLaw.integral_comp_measurePreserving hMP
      (g := fun x => (Real.log ‖P x‖ - (1 / 2) * Real.log EP) ^ 2)
      ((hP.norm.log.sub measurable_const).pow_const 2).aestronglyMeasurable, hDevFun]
    simpa only [Nat.cast_add, Nat.cast_one] using hSum.2

end PeriodicBands
