module

public import NHBandPoisson.IndependentGammaSeriesLaplace
public import NHBandPoisson.IndependentRealSumWithShift
public import NHBandPoisson.PoissonSwitchBridgeEnergyOmittedLogLaplace

/-! Scaling gamma shapes interpolates linearly between the two
omitted log transforms while keeping the omitted mean fixed. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyFractionalOmittedLaw (N : ℕ) (s : ℝ) (hs : 0 < s) : ProbabilityMeasure ℝ :=
  independentGammaSeriesLaw (fun _ ↦ s/2) (fun k ↦ 2*poissonSwitchBridgeSineVariance (N+k))
    (fun _ ↦ half_pos hs) (fun k ↦ mul_pos (by norm_num) (poissonSwitchBridgeSineVariance_pos (N+k)))

def poissonSwitchBridgeEnergyFractionalTwoGammaComponent (N : ℕ) (s : ℝ) (hs : s < 1) (b : Bool) :
    ProbabilityMeasure ℝ :=
  gammaProbabilityMeasure ((1-s)*poissonSwitchBridgeEnergyTwoGammaShape N b)
    (poissonSwitchBridgeEnergyTwoGammaScale N b)
    (mul_pos (sub_pos.mpr hs) (poissonSwitchBridgeEnergyTwoGammaShape_pos N b))
    (poissonSwitchBridgeEnergyTwoGammaScale_pos N b)

def poissonSwitchBridgeEnergyFractionalTwoGammaOmittedLaw (N : ℕ) (s : ℝ) (hs : s < 1) :
    ProbabilityMeasure ℝ :=
  independentRealSumWithShiftLaw ((1-s)*poissonSwitchBridgeEnergyTwoGammaShift N)
    (poissonSwitchBridgeEnergyFractionalTwoGammaComponent N s hs false)
    (poissonSwitchBridgeEnergyFractionalTwoGammaComponent N s hs true)

def poissonSwitchBridgeEnergyInterpolatedOmittedLaw (N : ℕ) (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    ProbabilityMeasure ℝ :=
  independentRealSumWithShiftLaw 0 (poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs)
    (poissonSwitchBridgeEnergyFractionalTwoGammaOmittedLaw N s hs')

private theorem summable_fractionalOmittedGamma_means (N : ℕ) (s : ℝ) :
    Summable (fun k : ℕ ↦ (s/2)*(2*poissonSwitchBridgeSineVariance (N+k))) := by
  have h := summable_poissonSwitchBridgeSineVariance_pow_tail (q:=1) (by decide) N
  refine (h.mul_left s).congr fun k ↦ ?_
  rw [pow_one]
  ring

theorem integrable_id_and_mean_poissonSwitchBridgeEnergyFractionalOmittedLaw
    (N : ℕ) (s : ℝ) (hs : 0 < s) :
    let P := (poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs : Measure ℝ)
    Integrable id P ∧ (∫ x, x ∂P) = s*poissonSwitchBridgeEnergyOmittedMean N := by
  obtain ⟨hI,h⟩ := integrable_id_and_mean_independentGammaSeriesLaw (fun _ ↦ s/2)
    (fun k ↦ 2*poissonSwitchBridgeSineVariance (N+k)) (fun _ ↦ half_pos hs)
    (fun k ↦ mul_pos (by norm_num) (poissonSwitchBridgeSineVariance_pos (N+k)))
    (summable_fractionalOmittedGamma_means N s)
  refine ⟨hI,h.trans ?_⟩
  have he (x : ℝ) : (s/2)*(2*x)=s*x := by ring
  simp_rw [he,tsum_mul_left,← poissonSwitchBridgeEnergyOmittedMean_eq_tsum]

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyFractionalOmittedLaw
    (N : ℕ) (s : ℝ) (hs : 0 < s) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, Real.exp (-u*x) ∂(poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs : Measure ℝ)) =
      Real.exp (s*poissonSwitchBridgeEnergyOmittedLogLaplace u N) := by
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  have h : (∫ y, Real.exp (-u*y) ∂(poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs : Measure ℝ)) =
      Real.exp (-(∑' k : ℕ, (s/2)*Real.log (1+u*(2*x k)))) :=
    integral_exp_neg_mul_independentGammaSeriesLaw _ _ _ _ (summable_fractionalOmittedGamma_means N s) hu
  rw [h,tsum_mul_left]
  have he (k : ℕ) : u*(2*x k)=2*u*x k := by ring
  simp_rw [he]
  congr 1
  unfold poissonSwitchBridgeEnergyOmittedLogLaplace x
  ring

theorem ae_poissonSwitchBridgeEnergyInterpolatedOmittedLaw_nonneg (N : ℕ) (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    ∀ᵐ t ∂(poissonSwitchBridgeEnergyInterpolatedOmittedLaw N s hs hs' : Measure ℝ), 0 ≤ t := by
  unfold poissonSwitchBridgeEnergyInterpolatedOmittedLaw
  apply ae_independentRealSumWithShiftLaw_nonneg le_rfl (ae_independentGammaSeriesLaw_nonneg _ _ _ _)
  unfold poissonSwitchBridgeEnergyFractionalTwoGammaOmittedLaw
  apply ae_independentRealSumWithShiftLaw_nonneg (mul_nonneg (sub_nonneg.mpr hs'.le)
    (poissonSwitchBridgeEnergyTwoGammaShift_nonneg N))
  · exact ae_realShapeGamma_nonneg _ _
  · exact ae_realShapeGamma_nonneg _ _

theorem integrable_id_and_mean_poissonSwitchBridgeEnergyInterpolatedOmittedLaw
    (N : ℕ) (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    let R := (poissonSwitchBridgeEnergyInterpolatedOmittedLaw N s hs hs' : Measure ℝ)
    Integrable id R ∧ (∫ x, x ∂R) = poissonSwitchBridgeEnergyOmittedMean N := by
  intro R
  let P := poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs
  let Q := poissonSwitchBridgeEnergyFractionalTwoGammaOmittedLaw N s hs'
  let a := poissonSwitchBridgeEnergyTwoGammaShape N
  let θ := poissonSwitchBridgeEnergyTwoGammaScale N
  let d := poissonSwitchBridgeEnergyTwoGammaShift N
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let γ := poissonSwitchBridgeEnergyFractionalTwoGammaComponent N s hs'
  have hP := integrable_id_and_mean_poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs
  have hShape (b : Bool) : 0 < (1-s)*a b := mul_pos (sub_pos.mpr hs') (poissonSwitchBridgeEnergyTwoGammaShape_pos N b)
  have hScale (b : Bool) : 0 < θ b := poissonSwitchBridgeEnergyTwoGammaScale_pos N b
  have hγ (b : Bool) : Integrable id (γ b : Measure ℝ) :=
    integrable_id_gammaProbabilityMeasure (hShape b) (hScale b)
  have hγm (b : Bool) : (∫ x, x ∂(γ b : Measure ℝ)) = (1-s)*a b*θ b :=
    integral_id_gammaProbabilityMeasure (hShape b) (hScale b)
  have hQ : Integrable id (Q : Measure ℝ) ∧ (∫ x, x ∂(Q : Measure ℝ)) = (1-s)*m := by
    obtain ⟨hI,h⟩ := integrable_id_and_mean_independentRealSumWithShiftLaw ((1-s)*d) (hγ false) (hγ true)
    refine ⟨hI,h.trans ?_⟩
    rw [hγm,hγm]
    have hm : d+a false*θ false+a true*θ true=m := (poissonSwitchBridgeEnergyTwoGamma_parameters N).1
    linear_combination (1-s)*hm
  obtain ⟨hI,h⟩ := integrable_id_and_mean_independentRealSumWithShiftLaw 0 hP.1 hQ.1
  refine ⟨hI,h.trans ?_⟩
  rw [hP.2,hQ.2]
  ring

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyInterpolatedOmittedLaw
    (N : ℕ) (s : ℝ) (hs : 0 < s) (hs' : s < 1) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, Real.exp (-u*x) ∂(poissonSwitchBridgeEnergyInterpolatedOmittedLaw N s hs hs' : Measure ℝ)) =
      Real.exp (s*poissonSwitchBridgeEnergyOmittedLogLaplace u N+
        (1-s)*poissonSwitchBridgeEnergyTwoGammaOmittedLogLaplace u N) := by
  let P := poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs
  let Q := poissonSwitchBridgeEnergyFractionalTwoGammaOmittedLaw N s hs'
  let a := poissonSwitchBridgeEnergyTwoGammaShape N
  let θ := poissonSwitchBridgeEnergyTwoGammaScale N
  let d := poissonSwitchBridgeEnergyTwoGammaShift N
  let γ := poissonSwitchBridgeEnergyFractionalTwoGammaComponent N s hs'
  let L := poissonSwitchBridgeEnergyOmittedLogLaplace u N
  let L' := poissonSwitchBridgeEnergyTwoGammaOmittedLogLaplace u N
  have hP : (∫ y, Real.exp (-u*y) ∂(P : Measure ℝ)) = Real.exp (s*L) :=
    integral_exp_neg_mul_poissonSwitchBridgeEnergyFractionalOmittedLaw N s hs hu
  have hQ : (∫ y, Real.exp (-u*y) ∂(Q : Measure ℝ)) = Real.exp ((1-s)*L') := by
    have hΓ (b : Bool) : (∫ y, Real.exp (-u*y) ∂(γ b : Measure ℝ)) =
        Real.exp (-((1-s)*a b)*Real.log (1+u*θ b)) :=
      integral_exp_neg_mul_realShapeGamma_scale (mul_pos (sub_pos.mpr hs')
        (poissonSwitchBridgeEnergyTwoGammaShape_pos N b)) (poissonSwitchBridgeEnergyTwoGammaScale_pos N b) hu
    change (∫ y, Real.exp (-u*y) ∂(independentRealSumWithShiftLaw ((1-s)*d) (γ false) (γ true) : Measure ℝ)) = _
    rw [integral_exp_neg_mul_independentRealSumWithShiftLaw,hΓ,hΓ,← Real.exp_add,← Real.exp_add]
    congr 1
    unfold L' poissonSwitchBridgeEnergyTwoGammaOmittedLogLaplace a θ d
    ring
  change (∫ y, Real.exp (-u*y) ∂(independentRealSumWithShiftLaw 0 P Q:Measure ℝ)) = _
  rw [integral_exp_neg_mul_independentRealSumWithShiftLaw,hP,hQ,mul_zero,Real.exp_zero,one_mul,← Real.exp_add]

end NHBandPoisson.PlanarPoissonSample
