module

public import NHBandPoisson.RingMassGeometricDeficit

/-! Reflection exchanges the two sides of a finite cell. Its expected
mass deficit is comparable to the adjacent square-root mass increment. -/

@[expose] public noncomputable section

open Function MeasureTheory Set

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

theorem integral_ringWindowFiniteCircleMass_cell_eq_complement
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (j : Fin (k+1)) (θ : unitInterval) :
    let μ := ((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath : Measure Profile)
    (∫ f, f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) ∂μ) =
      ∫ f, f ((unitIntervalRingCellTime j (unitIntervalRingCellComplement θ):ℝ):UnitAddCircle) ∂μ := by
  intro μ
  let b := j+(j+1)
  let u : UnitAddCircle := (unitIntervalRingCellTime j θ:ℝ)
  let v : UnitAddCircle := (unitIntervalRingCellTime j (unitIntervalRingCellComplement θ):ℝ)
  let T := circleMassTranslate (blockCoordinate b:UnitAddCircle)
  let E (f : Profile) := f v
  have hT : Measurable T := (continuous_circleMassTranslate (blockCoordinate b:UnitAddCircle)).measurable
  have hR : Measurable circleMassReflect := continuous_circleMassReflect.measurable
  have hMapT : μ.map T = μ := congrArg ProbabilityMeasure.toMeasure
    (ringWindowFiniteCircleMassLaw_map_translate m k hk left hU hBulk hCount b)
  have hMapR : μ.map circleMassReflect = μ := congrArg ProbabilityMeasure.toMeasure
    (ringWindowFiniteCircleMassLaw_map_reflect m k hk left hU hBulk hCount)
  have hMap : μ.map (circleMassReflect ∘ T) = μ := by
    rw [← Measure.map_map hR hT,hMapT,hMapR]
  have hθ : unitIntervalRingCellComplement (unitIntervalRingCellComplement θ) = θ := by
    apply Subtype.ext
    change 1-(1-(θ:ℝ)) = _
    ring
  have hArg : -v+(blockCoordinate b:UnitAddCircle) = u := by
    dsimp only [v,u]
    rw [coe_unitIntervalRingCellTime_neg ((by decide : 2 ≤ 4).trans hk),hθ,
      coe_unitIntervalRingCellTime,coe_unitIntervalRingCellTime,add_right_comm,
      ← coe_blockCoordinate_add,show -(j+1)+b = j by dsimp [b]; abel]
  have hEval (f : Profile) : E ((circleMassReflect ∘ T) f) = f u := by
    change f (-v+(blockCoordinate b:UnitAddCircle)) = _
    rw [hArg]
  have hE : Measurable E := (continuous_eval_const v).measurable
  change (∫ f, f u ∂μ) = ∫ f, E f ∂μ
  simp_rw [← hEval]
  rw [← integral_map (hR.comp hT).aemeasurable hE.aestronglyMeasurable,hMap]

theorem ringWindowFiniteCircleMass_cellDeficit_bounds
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (j : Fin (k+1)) (θ : unitInterval) :
    let μ := ((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath : Measure Profile)
    let E := ∫ f, (Real.sqrt (f (blockCoordinate (j+1):UnitAddCircle))-
      Real.sqrt (f (blockCoordinate j:UnitAddCircle)))^2 ∂μ
    let D := 1-(∫ f, f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) ∂μ)
    (θ:ℝ)*(1-(θ:ℝ))*E ≤ D ∧ D ≤ E/2 := by
  intro μ E D
  let X (f : Profile) := f (blockCoordinate j:UnitAddCircle)
  let Y (f : Profile) := f (blockCoordinate (j+1):UnitAddCircle)
  let R (f : Profile) := (Real.sqrt (Y f)-Real.sqrt (X f))^2
  let F (η : unitInterval) (f : Profile) := f ((unitIntervalRingCellTime j η:ℝ):UnitAddCircle)
  let θ' := unitIntervalRingCellComplement θ
  let w := (θ:ℝ)*(1-(θ:ℝ))
  have hX : Integrable X μ := integrable_ringWindowFiniteCircleMass_site k left U j
  have hY : Integrable Y μ := integrable_ringWindowFiniteCircleMass_site k left U (j+1)
  have hX' : (∫ f, X f ∂μ) = 1 := integral_ringWindowFiniteCircleMass_site_eq_one m k hk left hU hBulk hCount j
  have hY' : (∫ f, Y f ∂μ) = 1 := integral_ringWindowFiniteCircleMass_site_eq_one
    m k hk left hU hBulk hCount (j+1)
  have hPos : ∀ᵐ f ∂μ, 0 < X f ∧ 0 < Y f :=
    (ae_ringWindowFiniteCircleMass_site_pos (W := m+2) k left U j).and
      (ae_ringWindowFiniteCircleMass_site_pos (W := m+2) k left U (j+1))
  have hGeo (η : unitInterval) : ∀ᵐ f ∂μ, F η f = weightedGeometricMass (X f) (Y f) η :=
    ae_ringWindowCircleMass_geometricCell (W := m+2) k ((by decide : 2 ≤ 4).trans hk) left U j η
  have hR : Continuous R := ((Real.continuous_sqrt.comp (continuous_eval_const _)).sub
    (Real.continuous_sqrt.comp (continuous_eval_const _))).fun_pow _
  have hRI : Integrable R μ := by
    apply (hX.add hY).mono' hR.aestronglyMeasurable
    filter_upwards [hPos] with f hf
    change ‖R f‖ ≤ X f+Y f
    rw [Real.norm_of_nonneg (show 0 ≤ R f from sq_nonneg _)]
    change (Real.sqrt (Y f)-Real.sqrt (X f))^2 ≤ X f+Y f
    nlinarith only [Real.sq_sqrt hf.1.le,Real.sq_sqrt hf.2.le,
      mul_nonneg (Real.sqrt_nonneg (X f)) (Real.sqrt_nonneg (Y f))]
  have hFI (η : unitInterval) : Integrable (F η) μ := by
    apply ((hX.const_mul (1-(η:ℝ))).add (hY.const_mul (η:ℝ))).mono'
      (continuous_eval_const _).aestronglyMeasurable
    filter_upwards [hPos,hGeo η] with f hf hEq
    change ‖F η f‖ ≤ (1-(η:ℝ))*X f+(η:ℝ)*Y f
    rw [hEq,Real.norm_of_nonneg (show 0 ≤ weightedGeometricMass (X f) (Y f) η from Real.exp_nonneg _)]
    exact exp_weighted_log_le_arithmetic hf.1 hf.2 η
  have hSym := integral_ringWindowFiniteCircleMass_cell_eq_complement m k hk left hU hBulk hCount j θ
  change (∫ f, F θ f ∂μ) = ∫ f, F θ' f ∂μ at hSym
  constructor
  · have hT := ((hX.const_mul (1-(θ:ℝ))).add (hY.const_mul (θ:ℝ))).sub (hRI.const_mul w)
    have hLe : ∀ᵐ f ∂μ, F θ f ≤ (1-(θ:ℝ))*X f+(θ:ℝ)*Y f-w*R f := by
      filter_upwards [hPos,hGeo θ] with f hf hEq
      rw [hEq]
      have h := weightedGeometricMass_le_arithmetic_sub_sqrt_increment hf.1 hf.2 θ
      have hR' : (Real.sqrt (X f)-Real.sqrt (Y f))^2 = R f := by dsimp [R]; ring
      rw [hR'] at h
      exact h
    have h := integral_mono_ae (hFI θ) hT hLe
    have hSub : (∫ f, (1-(θ:ℝ))*X f+(θ:ℝ)*Y f-w*R f ∂μ) =
        (∫ f, (1-(θ:ℝ))*X f+(θ:ℝ)*Y f ∂μ)-(∫ f, w*R f ∂μ) :=
      integral_sub ((hX.const_mul _).add (hY.const_mul _)) (hRI.const_mul _)
    have hAdd : (∫ f, (1-(θ:ℝ))*X f+(θ:ℝ)*Y f ∂μ) =
        (∫ f, (1-(θ:ℝ))*X f ∂μ)+(∫ f, (θ:ℝ)*Y f ∂μ) :=
      integral_add (hX.const_mul _) (hY.const_mul _)
    change (∫ f, F θ f ∂μ) ≤ ∫ f, (1-(θ:ℝ))*X f+(θ:ℝ)*Y f-w*R f ∂μ at h
    rw [hSub,hAdd,integral_const_mul,integral_const_mul,integral_const_mul,hX',hY'] at h
    change w*(∫ f, R f ∂μ) ≤ 1-(∫ f, F θ f ∂μ)
    linarith only [h]
  · have hLe : ∀ᵐ f ∂μ, X f+Y f-R f ≤ F θ f+F θ' f := by
      filter_upwards [hPos,hGeo θ,hGeo θ'] with f hf hEq hEq'
      rw [hEq,hEq']
      have h := weightedGeometricMass_add_unitIntervalRingCellComplement_ge hf.1 hf.2 θ
      have hR' : (Real.sqrt (X f)-Real.sqrt (Y f))^2 = R f := by dsimp [R]; ring
      rw [hR'] at h
      exact h
    have h := integral_mono_ae ((hX.add hY).sub hRI) ((hFI θ).add (hFI θ')) hLe
    have hSub : (∫ f, X f+Y f-R f ∂μ) =
        (∫ f, X f+Y f ∂μ)-(∫ f, R f ∂μ) := integral_sub (hX.add hY) hRI
    change (∫ f, X f+Y f-R f ∂μ) ≤ ∫ f, F θ f+F θ' f ∂μ at h
    rw [hSub,integral_add hX hY,integral_add (hFI θ) (hFI θ'),hX',hY',← hSym] at h
    change 1-(∫ f, F θ f ∂μ) ≤ (∫ f, R f ∂μ)/2
    linarith only [h]

end NHBandPoisson
