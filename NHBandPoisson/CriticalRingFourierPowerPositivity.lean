module

public import NHBandPoisson.ExponentialTentFourierNonzero
public import NHBandPoisson.RingCenteredBridgeMaximumSupport

/-! Each nonconstant Fourier mode has strictly positive expected
energy in any critical profile law equivalent to the reference. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem unitIntervalNormalizedExponentialPath_smul_arg (a b : ℝ) (f : C(unitInterval, ℝ)) :
    unitIntervalNormalizedExponentialPath a (b • f) =
      unitIntervalNormalizedExponentialPath (a*b) f := by
  have h : exponentialPath a (b • f) = exponentialPath (a*b) f := by
    ext t
    simp only [exponentialPath_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
  unfold unitIntervalNormalizedExponentialPath
  rw [h]

theorem measure_nonzero_circleMassFourierCoordinate_normalizedBridge_pos
    {a : ℝ} (ha : 0 < a) {j : ℤ} (hj : j ≠ 0) :
    0 < ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))
        {f | circleMassFourierCoordinate j (ringPeriodicPath f) ≠ 0} := by
  let X := C(unitInterval, ℝ)
  let P := quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one
  let Q := quadraticRingCenteredBridgeLaw 0 le_rfl zero_lt_one
  let G := unitIntervalNormalizedExponentialPath a
  let F (f : X) := circleMassFourierCoordinate j (ringPeriodicPath (G f))
  let V : Set X := {f | circleMassFourierCoordinate j (ringPeriodicPath f) ≠ 0}
  let U : Set X := {f | F f ≠ 0}
  have hG : Measurable G := (continuous_unitIntervalNormalizedExponentialPath a).measurable
  have hF : Continuous F := (continuous_circleMassFourierCoordinate j).comp
    (continuous_ringPeriodicPath.comp (continuous_unitIntervalNormalizedExponentialPath a))
  have hV : MeasurableSet V := (isOpen_ne_fun
    ((continuous_circleMassFourierCoordinate j).comp continuous_ringPeriodicPath) continuous_const).measurableSet
  have hU : IsOpen U := isOpen_ne_fun hF continuous_const
  obtain ⟨n,hn⟩ := exists_exponentialTent_nonzero_circleMassFourierCoordinate hj
  let c := quadraticRingBridgeScale 0
  let b := (n:ℝ)/(a*c)
  let x := b • quadraticRingCenteredBridgeMidpointDirection 0
  have hc : 0 < c := quadraticRingBridgeScale_pos (by norm_num)
  have hScale : a*(b*c) = (n:ℝ) := by
    dsimp [b]
    field_simp [ha.ne',hc.ne']
  have hVal : G x = unitIntervalNormalizedExponentialPath (n:ℝ) unitIntervalBridgeMidpointTent := by
    unfold G x quadraticRingCenteredBridgeMidpointDirection
    change unitIntervalNormalizedExponentialPath a (b • (c • unitIntervalCenteredPath unitIntervalBridgeMidpointTent)) = _
    rw [smul_smul,← unitIntervalCenteredPath.map_smul,unitIntervalNormalizedExponentialPath_centered_eq,
      unitIntervalNormalizedExponentialPath_smul_arg,hScale]
  have hx : x ∈ U := by
    change circleMassFourierCoordinate j (ringPeriodicPath (G x)) ≠ 0
    rwa [hVal]
  obtain ⟨r,hr,hR⟩ := (Metric.isOpen_iff.mp hU) x hx
  have hPos : 0 < (Q : Measure X) U :=
    (measure_quadraticRingCenteredBridge_ball_midpointDirection_pos le_rfl zero_lt_one b hr).trans_le
      (measure_mono hR)
  unfold Q quadraticRingCenteredBridgeLaw at hPos
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply unitIntervalCenteredPath.continuous.measurable
    hU.measurableSet] at hPos
  change 0 < (P.map G : Measure X) V
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hG hV]
  have he : unitIntervalCenteredPath ⁻¹' U = G ⁻¹' V := by
    ext f
    change circleMassFourierCoordinate j (ringPeriodicPath (G (unitIntervalCenteredPath f))) ≠ 0 ↔
      circleMassFourierCoordinate j (ringPeriodicPath (G f)) ≠ 0
    rw [show G (unitIntervalCenteredPath f) = G f from unitIntervalNormalizedExponentialPath_centered_eq a f]
  rwa [he] at hPos

theorem integral_sq_circleMassFourierCoordinate_pos_of_reference_comparison
    (R : ProbabilityMeasure C(unitInterval, ℝ)) {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hUpper : ∀ V : Set C(unitInterval, ℝ), MeasurableSet V →
      (R : Measure C(unitInterval, ℝ)).real V ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real V))
    (hLower : ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)) ≪
        (R : Measure C(unitInterval, ℝ))) {j : ℤ} (hj : j ≠ 0) :
    0 < ∫ f, ‖circleMassFourierCoordinate j f‖^2 ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)) := by
  let X := C(UnitAddCircle, ℝ)
  let S := (R.map ringPeriodicPath : Measure X)
  let Z (f : X) := ‖circleMassFourierCoordinate j f‖^2
  let V : Set X := {f | circleMassFourierCoordinate j f ≠ 0}
  have hV : MeasurableSet V := (isOpen_ne_fun (continuous_circleMassFourierCoordinate j)
    continuous_const).measurableSet
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hUpper 2).1
  have hNorm := integrable_norm_pow_map_ringPeriodicPath R 2 hN
  have hI : Integrable Z S := by
    have hZ : Continuous Z := (continuous_circleMassFourierCoordinate j).norm.pow 2
    refine ((hNorm.add (integrable_const 1)).const_mul 2).mono' hZ.aestronglyMeasurable
      (ae_of_all _ fun f ↦ ?_)
    change ‖Z f‖ ≤ 2*(‖f‖^2+1)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_circleMassFourierCoordinate_le j f) 2).trans
      (by nlinarith [sq_nonneg (‖f‖-1)])
  have hPos : 0 < S V := by
    unfold S
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply continuous_ringPeriodicPath.measurable hV]
    apply pos_iff_ne_zero.mpr
    intro hZero
    exact (measure_nonzero_circleMassFourierCoordinate_normalizedBridge_pos ha hj).ne'
      (hLower hZero)
  change 0 < ∫ f, Z f ∂S
  by_contra! hZero
  have hE : (∫ f, Z f ∂S) = 0 := hZero.antisymm (integral_nonneg fun _ ↦ sq_nonneg _)
  have hAE := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hI).mp hE
  apply hPos.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hAE] with f hf hn
  have hp : 0 < Z f := sq_pos_of_pos (norm_pos_iff.mpr hn)
  exact hp.ne' hf

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem circleMassCovariancePath_fourierCoeff_re_pos_of_reference_comparison
    (R : ProbabilityMeasure C(unitInterval, ℝ)) {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hUpper : ∀ V : Set C(unitInterval, ℝ), MeasurableSet V →
      (R : Measure C(unitInterval, ℝ)).real V ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real V))
    (hLower : ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)) ≪
        (R : Measure C(unitInterval, ℝ)))
    (hStat : ∀ u : UnitAddCircle,
      (R.map ringPeriodicPath).map (circleMassTranslate u) = R.map ringPeriodicPath)
    {j : ℤ} (hj : j ≠ 0) :
    0 < (fourierCoeff (circleMassCovariancePath
      (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))) j).re := by
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hUpper 2).1
  rw [circleMassCovariancePath_fourierCoeff (R.map ringPeriodicPath)
    (integrable_norm_pow_map_ringPeriodicPath R 2 hN) hStat,Complex.ofReal_re]
  exact integral_sq_circleMassFourierCoordinate_pos_of_reference_comparison R ha hC hUpper hLower hj

end NHBandPoisson
