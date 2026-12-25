module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadrature
public import NHBandPoisson.LogQuadraticDefectResolventIntegral

/-! Finite independent gamma laws give an exact transform
and an integral formula for the log transform relative to mean correction. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Interval

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyGammaQuadratureOmittedLogLaplace (u : ℝ) (N : ℕ)
    {d : ℕ} (hd : 0 < d) : ℝ :=
  (-u)*poissonSwitchBridgeEnergyGammaQuadratureShift N hd-
    ∑ x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd,
      poissonSwitchBridgeEnergyGammaQuadratureShape x*
        Real.log (1+u*poissonSwitchBridgeEnergyGammaQuadratureScale x)

def poissonSwitchBridgeEnergyGammaQuadratureLaplace (u : ℝ) (N : ℕ) {d : ℕ} (hd : 0 < d) : ℝ :=
  poissonSwitchBridgeEnergyPartialLaplace u N*
    Real.exp (poissonSwitchBridgeEnergyGammaQuadratureOmittedLogLaplace u N hd)

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    (∫ t, Real.exp (-u*t) ∂(poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd : Measure ℝ)) =
      Real.exp (poissonSwitchBridgeEnergyGammaQuadratureOmittedLogLaplace u N hd) := by
  let α := poissonSwitchBridgeEnergyGammaQuadratureShape (N:=N) (hd:=hd)
  let θ := poissonSwitchBridgeEnergyGammaQuadratureScale (N:=N) (hd:=hd)
  let δ := poissonSwitchBridgeEnergyGammaQuadratureShift N hd
  let P (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) :=
    gammaProbabilityMeasure (α x) (θ x) (poissonSwitchBridgeEnergyGammaQuadratureShape_pos x)
      (poissonSwitchBridgeEnergyGammaQuadratureScale_pos x)
  have h (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) :
      (∫ t, Real.exp (-u*t) ∂(P x : Measure ℝ)) = Real.exp (-(α x*Real.log (1+u*θ x))) := by
    rw [← neg_mul]
    exact integral_exp_neg_mul_realShapeGamma_scale (poissonSwitchBridgeEnergyGammaQuadratureShape_pos x)
      (poissonSwitchBridgeEnergyGammaQuadratureScale_pos x) hu
  change (∫ t, Real.exp (-u*t) ∂(finiteIndependentRealSumWithShiftLaw δ P : Measure ℝ)) = _
  rw [integral_exp_neg_mul_finiteIndependentRealSumWithShiftLaw]
  simp_rw [h,← Real.exp_sum,← Real.exp_add,Finset.sum_neg_distrib,← sub_eq_add_neg]
  rfl

theorem integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) :
    let R := (poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd : Measure ℝ)
    Integrable id R ∧ (∫ t, t ∂R) = poissonSwitchBridgeEnergyOmittedMean N := by
  let α := poissonSwitchBridgeEnergyGammaQuadratureShape (N:=N) (hd:=hd)
  let θ := poissonSwitchBridgeEnergyGammaQuadratureScale (N:=N) (hd:=hd)
  let δ := poissonSwitchBridgeEnergyGammaQuadratureShift N hd
  let P (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) :=
    gammaProbabilityMeasure (α x) (θ x) (poissonSwitchBridgeEnergyGammaQuadratureShape_pos x)
      (poissonSwitchBridgeEnergyGammaQuadratureScale_pos x)
  have h (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) :
      (∫ t, t ∂(P x : Measure ℝ)) = α x*θ x :=
    integral_id_gammaProbabilityMeasure (poissonSwitchBridgeEnergyGammaQuadratureShape_pos x)
      (poissonSwitchBridgeEnergyGammaQuadratureScale_pos x)
  obtain ⟨hI,hM⟩ := integrable_id_and_mean_finiteIndependentRealSumWithShiftLaw δ P
    (fun x ↦ integrable_id_gammaProbabilityMeasure (poissonSwitchBridgeEnergyGammaQuadratureShape_pos x)
      (poissonSwitchBridgeEnergyGammaQuadratureScale_pos x))
  simp_rw [h] at hM
  exact ⟨hI,hM.trans (poissonSwitchBridgeEnergyGammaQuadrature_parameters N hd).1⟩

def poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw (N : ℕ) {d : ℕ}
    (hd : 0 < d) : ProbabilityMeasure ℝ :=
  poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N
    (poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd)

theorem integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    (∫ t, Real.exp (-u*t) ∂(poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd : Measure ℝ)) =
      poissonSwitchBridgeEnergyGammaQuadratureLaplace (u/(4/Real.pi)) N hd := by
  rw [poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw,
    integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw,
    integral_exp_neg_mul_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd (by positivity)]
  rfl

set_option maxHeartbeats 3900000 in
theorem intervalIntegrable_and_integral_gammaQuadrature_log_resolvent
    (N : ℕ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
    let F (t : ℝ) := 2*t*(∑ x ∈ Q.nodes, Q.weight x/(1+2*t*x))
    IntervalIntegrable F volume 0 u ∧
      (∫ t in 0..u, F t) = Real.log (poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd)-
        Real.log (poissonSwitchBridgeEnergyMeanCorrectedLaplace u N) := by
  intro Q F
  let α := poissonSwitchBridgeEnergyGammaQuadratureShape (N:=N) (hd:=hd)
  let θ := poissonSwitchBridgeEnergyGammaQuadratureScale (N:=N) (hd:=hd)
  let δ := poissonSwitchBridgeEnergyGammaQuadratureShift N hd
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let ι := PoissonSwitchBridgeEnergyGammaQuadratureNode N hd
  let K (x : ι) (t : ℝ) := 2*t*Q.weight x.val/(1+2*t*x.val)
  have hK (x : ι) : IntervalIntegrable (K x) volume 0 u ∧
      (∫ t in 0..u, K x t) = α x*(u*θ x-Real.log (1+u*θ x)) := by
    obtain ⟨hI,hE⟩ := intervalIntegrable_and_integral_two_mul_weighted_resolvent
      (w:=Q.weight x.val) hu (Q.nodes_mem x.val x.property).1
    refine ⟨hI,hE.trans ?_⟩
    have he : u*θ x = 2*u*x.val := by unfold θ poissonSwitchBridgeEnergyGammaQuadratureScale; ring
    rw [he]
    unfold α poissonSwitchBridgeEnergyGammaQuadratureShape
    ring
  have he (t : ℝ) : F t = ∑ x : ι, K x t := by
    unfold F K
    rw [Q.nodes.sum_coe_sort (fun x ↦ 2*t*Q.weight x/(1+2*t*x)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_div_assoc]
  refine ⟨(IntervalIntegrable.sum Finset.univ (fun x _ ↦ (hK x).1)).congr
    (fun t _ ↦ by rw [Finset.sum_apply,he]),?_⟩
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun x _ ↦ (hK x).1)]
  simp_rw [fun x ↦ (hK x).2]
  have hm : δ+∑ x : ι, α x*θ x = m := (poissonSwitchBridgeEnergyGammaQuadrature_parameters N hd).1
  have hp := (poissonSwitchBridgeEnergyPartialLaplace_pos hu N).ne'
  unfold poissonSwitchBridgeEnergyGammaQuadratureLaplace poissonSwitchBridgeEnergyMeanCorrectedLaplace
  rw [Real.log_mul hp (Real.exp_pos _).ne',Real.log_mul (Real.exp_pos _).ne' hp,Real.log_exp,Real.log_exp]
  change (∑ x : ι, α x*(u*θ x-Real.log (1+u*θ x))) =
    (Real.log (poissonSwitchBridgeEnergyPartialLaplace u N)+
      (-u*δ-∑ x : ι, α x*Real.log (1+u*θ x)))-
      (-u*m+Real.log (poissonSwitchBridgeEnergyPartialLaplace u N))
  simp_rw [mul_sub,Finset.sum_sub_distrib,mul_left_comm (α _) u,← Finset.mul_sum]
  linear_combination u*hm

end NHBandPoisson.PlanarPoissonSample
