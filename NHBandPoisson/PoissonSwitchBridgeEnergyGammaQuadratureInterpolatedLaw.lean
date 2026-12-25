module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureLaplace
public import NHBandPoisson.PoissonSwitchBridgeEnergyInterpolatedOmittedLaw
public import NHBandPoisson.FiniteGammaQuantileSum

/-! Scaling the gamma shapes interpolates between the two omitted log
transforms while keeping the exact omitted mean. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyGammaQuadratureFractionalRemainderLaw (N : ℕ) {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs : s < 1) : ProbabilityMeasure ℝ :=
  finiteGammaSumWithShiftLaw ((1-s)*poissonSwitchBridgeEnergyGammaQuadratureShift N hd)
    (fun x ↦ (1-s)*poissonSwitchBridgeEnergyGammaQuadratureShape x)
    (poissonSwitchBridgeEnergyGammaQuadratureScale (N:=N) (hd:=hd))
    (fun x ↦ mul_pos (sub_pos.mpr hs) (poissonSwitchBridgeEnergyGammaQuadratureShape_pos x))
    poissonSwitchBridgeEnergyGammaQuadratureScale_pos

def poissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw (N : ℕ) {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1) : ProbabilityMeasure ℝ :=
  independentRealSumWithShiftLaw 0 (poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs)
    (poissonSwitchBridgeEnergyGammaQuadratureFractionalRemainderLaw N hd s hs')

theorem integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    let R := (poissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw N hd s hs hs' : Measure ℝ)
    Integrable id R ∧ (∫ x, x ∂R) = poissonSwitchBridgeEnergyOmittedMean N := by
  intro R
  let P := poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs
  let Q := poissonSwitchBridgeEnergyGammaQuadratureFractionalRemainderLaw N hd s hs'
  let α := poissonSwitchBridgeEnergyGammaQuadratureShape (N:=N) (hd:=hd)
  let θ := poissonSwitchBridgeEnergyGammaQuadratureScale (N:=N) (hd:=hd)
  let δ := poissonSwitchBridgeEnergyGammaQuadratureShift N hd
  let m := poissonSwitchBridgeEnergyOmittedMean N
  have hP : Integrable id (P : Measure ℝ) ∧ (∫ x, x ∂(P : Measure ℝ)) = s*m :=
    integrable_id_and_mean_poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs
  have hQ : Integrable id (Q : Measure ℝ) ∧ (∫ x, x ∂(Q : Measure ℝ)) = (1-s)*m := by
    obtain ⟨hI,h⟩ := integrable_id_and_mean_finiteGammaSumWithShiftLaw ((1-s)*δ)
      (fun x ↦ (1-s)*α x) θ
      (fun x ↦ mul_pos (sub_pos.mpr hs') (poissonSwitchBridgeEnergyGammaQuadratureShape_pos x))
      poissonSwitchBridgeEnergyGammaQuadratureScale_pos
    refine ⟨hI,h.trans ?_⟩
    have hm : δ+∑ x, α x*θ x = m := (poissonSwitchBridgeEnergyGammaQuadrature_parameters N hd).1
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [← mul_add,hm]
  obtain ⟨hI,h⟩ := integrable_id_and_mean_independentRealSumWithShiftLaw 0 hP.1 hQ.1
  refine ⟨hI,h.trans ?_⟩
  rw [hP.2,hQ.2]
  ring

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs' : s < 1) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, Real.exp (-u*x) ∂(poissonSwitchBridgeEnergyGammaQuadratureInterpolatedLaw N hd s hs hs' : Measure ℝ)) =
      Real.exp (s*poissonSwitchBridgeEnergyOmittedLogLaplace u N+
        (1-s)*poissonSwitchBridgeEnergyGammaQuadratureOmittedLogLaplace u N hd) := by
  let P := poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs
  let Q := poissonSwitchBridgeEnergyGammaQuadratureFractionalRemainderLaw N hd s hs'
  let α := poissonSwitchBridgeEnergyGammaQuadratureShape (N:=N) (hd:=hd)
  let θ := poissonSwitchBridgeEnergyGammaQuadratureScale (N:=N) (hd:=hd)
  let δ := poissonSwitchBridgeEnergyGammaQuadratureShift N hd
  let L := poissonSwitchBridgeEnergyGammaQuadratureOmittedLogLaplace u N hd
  have hP : (∫ y, Real.exp (-u*y) ∂(P : Measure ℝ)) =
      Real.exp (s*poissonSwitchBridgeEnergyOmittedLogLaplace u N) :=
    integral_exp_neg_mul_poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs hu
  have hQ : (∫ y, Real.exp (-u*y) ∂(Q : Measure ℝ)) = Real.exp ((1-s)*L) := by
    have h := integral_exp_neg_mul_finiteGammaSumWithShiftLaw ((1-s)*δ)
      (fun x ↦ (1-s)*α x) θ
      (fun x ↦ mul_pos (sub_pos.mpr hs') (poissonSwitchBridgeEnergyGammaQuadratureShape_pos x))
      poissonSwitchBridgeEnergyGammaQuadratureScale_pos hu
    change (∫ y, Real.exp (-u*y) ∂(Q : Measure ℝ)) = _ at h
    rw [h,← Real.exp_sum,← Real.exp_add]
    congr 1
    have he (x : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) :
        -((1-s)*α x)*Real.log (1+u*θ x) = -(1-s)*(α x*Real.log (1+u*θ x)) := by ring
    simp_rw [he,← Finset.mul_sum]
    unfold L poissonSwitchBridgeEnergyGammaQuadratureOmittedLogLaplace δ α θ
    ring
  change (∫ y, Real.exp (-u*y) ∂(independentRealSumWithShiftLaw 0 P Q : Measure ℝ)) = _
  rw [integral_exp_neg_mul_independentRealSumWithShiftLaw,hP,hQ,mul_zero,Real.exp_zero,one_mul,← Real.exp_add]

end NHBandPoisson.PlanarPoissonSample
