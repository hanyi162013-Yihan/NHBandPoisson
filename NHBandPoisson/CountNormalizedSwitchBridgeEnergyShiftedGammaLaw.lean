module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedLaw
public import NHBandPoisson.PoissonSwitchBridgeSinePowerSums
public import NHBandPoisson.RealShapeGammaMoments

/-! A nonnegative shifted gamma law uses the first three omitted
sine-variance power sums to match the log-Laplace coefficients. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyGammaShape (N : ℕ) : ℝ :=
  (poissonSwitchBridgeSineVariancePowerTail 2 N)^3 /
    (2*(poissonSwitchBridgeSineVariancePowerTail 3 N)^2)

def poissonSwitchBridgeEnergyGammaScale (N : ℕ) : ℝ :=
  2*poissonSwitchBridgeSineVariancePowerTail 3 N / poissonSwitchBridgeSineVariancePowerTail 2 N

def poissonSwitchBridgeEnergyGammaShift (N : ℕ) : ℝ :=
  poissonSwitchBridgeEnergyOmittedMean N -
    (poissonSwitchBridgeSineVariancePowerTail 2 N)^2/poissonSwitchBridgeSineVariancePowerTail 3 N

theorem poissonSwitchBridgeEnergyGammaShape_pos (N : ℕ) :
    0 < poissonSwitchBridgeEnergyGammaShape N := by
  have h₂ := poissonSwitchBridgeSineVariancePowerTail_pos (q:=2) (by decide) N
  have h₃ := poissonSwitchBridgeSineVariancePowerTail_pos (q:=3) (by decide) N
  unfold poissonSwitchBridgeEnergyGammaShape
  positivity

theorem poissonSwitchBridgeEnergyGammaScale_pos (N : ℕ) :
    0 < poissonSwitchBridgeEnergyGammaScale N := by
  have h₂ := poissonSwitchBridgeSineVariancePowerTail_pos (q:=2) (by decide) N
  have h₃ := poissonSwitchBridgeSineVariancePowerTail_pos (q:=3) (by decide) N
  unfold poissonSwitchBridgeEnergyGammaScale
  positivity

theorem poissonSwitchBridgeEnergyGammaShift_nonneg (N : ℕ) :
    0 ≤ poissonSwitchBridgeEnergyGammaShift N := by
  unfold poissonSwitchBridgeEnergyGammaShift
  rw [poissonSwitchBridgeEnergyOmittedMean_eq_first_powerTail]
  apply sub_nonneg.mpr
  exact (div_le_iff₀ (poissonSwitchBridgeSineVariancePowerTail_pos (q:=3) (by decide) N)).mpr
    (sq_second_powerTail_le_first_mul_third_powerTail N)

theorem poissonSwitchBridgeEnergyGamma_parameters (N : ℕ) :
    let α := poissonSwitchBridgeEnergyGammaShape N
    let θ := poissonSwitchBridgeEnergyGammaScale N
    let δ := poissonSwitchBridgeEnergyGammaShift N
    δ+α*θ = poissonSwitchBridgeEnergyOmittedMean N ∧
      α*θ^2 = poissonSwitchBridgeEnergyOmittedVariance N ∧
      α*θ^3 = 4*poissonSwitchBridgeSineVariancePowerTail 3 N ∧
      α*θ^4 = 8*(poissonSwitchBridgeSineVariancePowerTail 3 N)^2 /
        poissonSwitchBridgeSineVariancePowerTail 2 N := by
  intro α θ δ
  let b := poissonSwitchBridgeSineVariancePowerTail 2 N
  let c := poissonSwitchBridgeSineVariancePowerTail 3 N
  have hb : 0 < b := poissonSwitchBridgeSineVariancePowerTail_pos (q:=2) (by decide) N
  have hc : 0 < c := poissonSwitchBridgeSineVariancePowerTail_pos (q:=3) (by decide) N
  rw [poissonSwitchBridgeEnergyOmittedVariance_eq_twice_second_powerTail]
  change (poissonSwitchBridgeEnergyOmittedMean N-b^2/c)+(b^3/(2*c^2))*(2*c/b) =
    poissonSwitchBridgeEnergyOmittedMean N ∧
    (b^3/(2*c^2))*(2*c/b)^2 = 2*b ∧
    (b^3/(2*c^2))*(2*c/b)^3 = 4*c ∧
    (b^3/(2*c^2))*(2*c/b)^4 = 8*c^2/b
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [hb.ne',hc.ne'] <;> ring

def poissonSwitchBridgeEnergyShiftedGammaRemainderLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  let ν : ProbabilityMeasure ℝ :=
    ⟨gammaMeasure (poissonSwitchBridgeEnergyGammaShape N) (poissonSwitchBridgeEnergyGammaScale N)⁻¹,
      isProbabilityMeasure_gammaMeasure (poissonSwitchBridgeEnergyGammaShape_pos N)
        (inv_pos.mpr (poissonSwitchBridgeEnergyGammaScale_pos N))⟩
  ν.map (fun x ↦ poissonSwitchBridgeEnergyGammaShift N+x)

def poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N)

theorem ae_poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N : Measure ℝ), 0 ≤ x := by
  let α := poissonSwitchBridgeEnergyGammaShape N
  let θ := poissonSwitchBridgeEnergyGammaScale N
  let δ := poissonSwitchBridgeEnergyGammaShift N
  have hδ : 0 ≤ δ := poissonSwitchBridgeEnergyGammaShift_nonneg N
  have hφ : Measurable (fun x : ℝ ↦ δ+x) := measurable_id.const_add _
  change ∀ᵐ x ∂(gammaMeasure α θ⁻¹).map (fun t ↦ δ+t), 0 ≤ x
  refine (ae_map_iff hφ.aemeasurable measurableSet_Ici).mpr ?_
  filter_upwards [ae_realShapeGamma_nonneg α θ⁻¹] with x hx
  exact add_nonneg hδ hx

theorem ae_poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ), 0 ≤ x := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let ν := (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N : Measure ℝ)
  let c := (4/Real.pi)⁻¹
  let X := poissonSwitchBridgeEnergyPartialSum N
  let F (p : C(unitInterval, ℝ) × ℝ) := c*(X p.1+p.2)
  have hF : Measurable F :=
    (((continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.comp measurable_fst).add measurable_snd).const_mul _
  change ∀ᵐ x ∂(μ.prod ν).map F, 0 ≤ x
  refine (ae_map_iff hF.aemeasurable measurableSet_Ici).mpr ?_
  have hS := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
    (ae_poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_nonneg N)
  filter_upwards [hS] with p hp
  exact mul_nonneg (by unfold c; positivity)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hp)

def poissonSwitchBridgeEnergyShiftedGammaLaplace (u : ℝ) (N : ℕ) : ℝ :=
  poissonSwitchBridgeEnergyPartialLaplace u N * Real.exp
    (-u*poissonSwitchBridgeEnergyGammaShift N -
      poissonSwitchBridgeEnergyGammaShape N*Real.log (1+u*poissonSwitchBridgeEnergyGammaScale N))

theorem integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw
    {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    (∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ)) =
      poissonSwitchBridgeEnergyShiftedGammaLaplace (u/(4/Real.pi)) N := by
  let v := u/(4/Real.pi)
  let α := poissonSwitchBridgeEnergyGammaShape N
  let θ := poissonSwitchBridgeEnergyGammaScale N
  let δ := poissonSwitchBridgeEnergyGammaShift N
  let ν := gammaMeasure α θ⁻¹
  have hα : 0 < α := poissonSwitchBridgeEnergyGammaShape_pos N
  have hθ : 0 < θ := poissonSwitchBridgeEnergyGammaScale_pos N
  have hv : 0 ≤ v := by unfold v; positivity
  have hpos : 0 < 1+v*θ := by positivity
  have hE : Measurable (fun x : ℝ ↦ Real.exp (-v*x)) :=
    Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hδ : Measurable (fun x : ℝ ↦ δ+x) := measurable_id.const_add _
  unfold poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw
  rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw]
  change poissonSwitchBridgeEnergyPartialLaplace v N *
    (∫ x, Real.exp (-v*x) ∂ν.map (fun x ↦ δ+x)) = _
  rw [integral_map hδ.aemeasurable hE.aestronglyMeasurable]
  change poissonSwitchBridgeEnergyPartialLaplace v N *
    (∫ x, Real.exp (-v*(δ+x)) ∂ν) =
      poissonSwitchBridgeEnergyPartialLaplace v N * Real.exp (-v*δ-α*Real.log (1+v*θ))
  congr 1
  simp_rw [mul_add,Real.exp_add,integral_const_mul]
  unfold ν
  rw [integral_exp_neg_mul_realShapeGamma hα (inv_pos.mpr hθ) hv]
  have hR : θ⁻¹/(θ⁻¹+v) = (1+v*θ)⁻¹ := by
    have hp : 0 < θ⁻¹+v := by positivity
    field_simp [hθ.ne',hpos.ne',hp.ne']
  rw [hR, Real.rpow_def_of_pos (inv_pos.mpr hpos), Real.log_inv,← Real.exp_add]
  congr 1
  ring

end NHBandPoisson.PlanarPoissonSample
