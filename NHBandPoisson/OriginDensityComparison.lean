module

public import NHBandPoisson.OriginInverseOverlap
public import NHBandPoisson.RingGammaAtOrigin
public import NHBandPoisson.RingMassRatioLower
public import NHBandPoisson.RingDensityLocalVariation

/-! At zero the marked inverse-overlap weight and the ordinary
Jacobian have the same expectation conditional on the right line. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def originRingWeightedDensity (i : Site W ℓ) (F : BandVector W ℓ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y in pinnedFreeDomain i,
    ringFiberBaseWeight i (y,0)*expectedInvariantJacobian 0 (ringFiberVector i y)*F (ringFiberVector i y)

private theorem ringFiber_baseWeight_snd (i : Site W ℓ) (y : PinnedFreeCoordinates i) (b : BandRows W ℓ) :
    ringFiberBaseWeight i (y,b)=ringFiberBaseWeight i (y,0) := rfl

private theorem measurable_zeroFiberGamma (i : Site W ℓ) :
    Measurable (fun p : RingEigenlineFiber i ↦
      ENNReal.ofReal (gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i p 0))) := by
  let T (p : RingEigenlineFiber i) : RingEigenlineFiber i × ℂ := (p,0)
  have hT : Measurable T := measurable_id.prodMk measurable_const
  have hM : Measurable ((fun p : RingEigenlineFiber i × ℂ ↦ ringFiberShiftedMatrix i p.1 p.2) ∘ T) :=
    (measurable_ringFiberShiftedMatrix i).comp hT
  exact ENNReal.measurable_ofReal.comp ((continuous_gammaAdjugateNumerator Adjacent).measurable.comp hM)

theorem measurable_originRingJacobianFactor (hℓ : 0<ℓ) (i : Site W ℓ) :
    Measurable (fun y : PinnedFreeCoordinates i ↦
      ringFiberBaseWeight i (y,0)*expectedInvariantJacobian 0 (ringFiberVector i y)) := by
  cases ℓ with
  | zero => omega
  | succ k =>
    have hB : Measurable (fun y : PinnedFreeCoordinates i ↦ ringFiberBaseWeight i (y,0)) :=
      (measurable_ringFiberBaseWeight i).comp (measurable_id.prodMk measurable_const)
    have hT : Measurable (fun y : PinnedFreeCoordinates i ↦ ((0:ℂ),ringFiberVector i y)) :=
      measurable_const.prodMk (measurable_ringFiberVector i)
    have hJ : Measurable (fun y : PinnedFreeCoordinates i ↦ expectedInvariantJacobian 0 (ringFiberVector i y)) := by
      change Measurable ((fun p : ℂ × BandVector W (k+1) ↦ expectedInvariantJacobian p.1 p.2) ∘
        fun y : PinnedFreeCoordinates i ↦ ((0:ℂ),ringFiberVector i y))
      exact (measurable_expectedInvariantJacobian (W := W) (k := k)).comp hT
    exact hB.mul hJ

private theorem ringGammaKacRiceDensity_zero_eq (i : Site W ℓ) :
    ringGammaKacRiceDensity i 0=∫⁻ y in pinnedFreeDomain i, ringFiberBaseWeight i (y,0)*
      (∫⁻ b, ENNReal.ofReal (gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i (y,b) 0))
        ∂rowsLaw W ℓ) := by
  unfold ringGammaKacRiceDensity ringFiberMeasure
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,Real.exp_zero,one_mul]
  have hG : Measurable (fun p : RingEigenlineFiber i ↦ ringFiberBaseWeight i p*
      ENNReal.ofReal (gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i p 0))) :=
    (measurable_ringFiberBaseWeight i).mul (measurable_zeroFiberGamma i)
  rw [lintegral_prod _ hG.aemeasurable]
  apply lintegral_congr
  intro y
  simp_rw [ringFiber_baseWeight_snd i y]
  exact lintegral_const_mul _ ((measurable_zeroFiberGamma i).comp (measurable_const.prodMk measurable_id))

theorem originRingWeightedDensity_one (i : Site W ℓ) :
    originRingWeightedDensity i (fun _ ↦ 1)=ringKacRiceDensity i 0 := by
  unfold originRingWeightedDensity ringKacRiceDensity ringFiberMeasure gaussianHolomorphicWeight
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,Real.exp_zero,one_mul,mul_one]
  have hB : Measurable (fun p : RingEigenlineFiber i ↦
      ENNReal.ofReal (‖ringFiberJacobian i p 0‖^2)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_ringFiberJacobian_joint i).comp (measurable_id.prodMk measurable_const)).norm.pow_const _)
  have hJ : Measurable (fun p : RingEigenlineFiber i ↦ ringFiberBaseWeight i p*
      ENNReal.ofReal (‖ringFiberJacobian i p 0‖^2)) := (measurable_ringFiberBaseWeight i).mul hB
  rw [lintegral_prod _ hJ.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedFreeDomain i)] with y hy
  simp_rw [ringFiber_baseWeight_snd i y]
  let g (b : BandRows W ℓ) := ENNReal.ofReal (‖ringFiberJacobian i (y,b) 0‖^2)
  have hg : Measurable g := by
    change Measurable ((fun p : RingEigenlineFiber i ↦ ENNReal.ofReal (‖ringFiberJacobian i p 0‖^2)) ∘
      fun b : BandRows W ℓ ↦ (y,b))
    exact hB.comp (measurable_const.prodMk measurable_id)
  change ringFiberBaseWeight i (y,0)*expectedInvariantJacobian 0 (ringFiberVector i y)=
    ∫⁻ b, ringFiberBaseWeight i (y,0)*g b ∂rowsLaw W ℓ
  rw [lintegral_const_mul _ hg]
  apply congrArg (ringFiberBaseWeight i (y,0)*·)
  have hJac := (expectedPinnedSquaredJacobian_eq_invariant i
    (x := (pinnedSpectralCoordinate i).symm (0,y)) hy).symm
  rw [pinnedSpectralCoordinate_symm_pin] at hJac
  unfold ringFiberVector
  rw [hJac]
  unfold expectedPinnedSquaredJacobian
  simp only [pinnedSpectralCoordinate_symm_pin]
  rfl

set_option maxHeartbeats 1300000 in
private theorem originFiber_compare (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    (y : PinnedFreeCoordinates i) (hy : y∈pinnedFreeDomain i) :
    let v := ringFiberVector i y
    let A := expectedInvariantJacobian 0 v
    let G := ∫⁻ b, ENNReal.ofReal (gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i (y,b) 0))
      ∂rowsLaw W ℓ
    ENNReal.ofReal (1/3)*A≤G ∧
      ENNReal.ofReal (Real.exp (-maxRingLogMassIncrement v))*A≤G ∧
      G≤ENNReal.ofReal (Real.exp (maxRingLogMassIncrement v))*A := by
  intro v A G
  let M := maxRingLogMassIncrement v
  let S (b : BandRows W ℓ) := ringFiberShiftedMatrix i (y,b) 0
  let B (b : BandRows W ℓ) := ENNReal.ofReal (inverseOverlapAdjugateNumerator (S b))
  have hMass := blockMass_pos_of_coords_ne_zero hW v hy
  have hA : (∫⁻ b, B b ∂rowsLaw W ℓ)=A :=
    (lintegral_inverseOverlapAdjugateNumerator_conditioned 0 v).trans
      (expectedInverseOverlapAdjugateNumerator_zero hW (by omega) v hMass)
  have hB : Measurable B := by
    let T (b : BandRows W ℓ) : RingEigenlineFiber i × ℂ := ((y,b),0)
    have hT : Measurable T := (measurable_const.prodMk measurable_id).prodMk measurable_const
    have hM : Measurable ((fun p : RingEigenlineFiber i × ℂ ↦ ringFiberShiftedMatrix i p.1 p.2) ∘ T) :=
      (measurable_ringFiberShiftedMatrix i).comp hT
    exact ENNReal.measurable_ofReal.comp (continuous_inverseOverlapAdjugateNumerator.measurable.comp hM)
  have hPin : v i=1 := pinnedVector_at_pin _ _
  have hS (b : BandRows W ℓ) : S b *ᵥ v=0 := by
    change (conditionedMatrix v ((0:ℂ) • v) b-(0:ℂ) • 1)*ᵥ v=0
    simp only [zero_smul,sub_zero]
    exact conditionedMatrix_mulVec_of_row_norm_pos v 0 (rowCoefficients_norm_sq_pos v hy) b
  have hLo {K : ℝ} (hK : 0≤K) (hL : ∀ j,3*K*blockMass v j≤neighborhoodMass v j) :
      ENNReal.ofReal K*A≤G := by
    rw [← hA,← lintegral_const_mul _ hB]
    apply lintegral_mono
    intro b
    change ENNReal.ofReal K*ENNReal.ofReal (inverseOverlapAdjugateNumerator (S b))≤
      ENNReal.ofReal (gammaAdjugateNumerator Adjacent (S b))
    rw [← ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    apply mul_inverseOverlapAdjugateNumerator_le_of_pinnedMassShare Adjacent (S b) v i hPin (hS b)
    intro a
    rw [rowSupportMass_eq_neighborhoodMass hW (by omega)]
    exact hL a.1
  refine ⟨hLo (by norm_num) (fun j ↦ by
    rw [show (3:ℝ)*(1/3)=1 by norm_num,one_mul]
    exact blockMass_le_neighborhoodMass v j),
    hLo (Real.exp_nonneg _) (three_exp_neg_maxRingLogMassIncrement_mul_le_neighborhoodMass v hMass),?_⟩
  rw [← hA,← lintegral_const_mul _ hB]
  apply lintegral_mono
  intro b
  change ENNReal.ofReal (gammaAdjugateNumerator Adjacent (S b))≤
    ENNReal.ofReal (Real.exp (maxRingLogMassIncrement v))*ENNReal.ofReal (inverseOverlapAdjugateNumerator (S b))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply gammaAdjugateNumerator_le_of_pinnedMassShare Adjacent (S b) v i hPin (hS b)
  intro a
  rw [rowSupportMass_eq_neighborhoodMass hW (by omega)]
  exact neighborhoodMass_le_maxRingLogMassIncrement v hMass a.1

theorem originRingWeightedDensity_compare (hW : 0<W) (hℓ : 4≤ℓ) (hℓ₀ : 0<ℓ) :
    let i := firstBandSite hW hℓ₀
    ENNReal.ofReal (1/3)*ringKacRiceDensity i 0≤ENNReal.ofReal (1/Real.pi) ∧
      originRingWeightedDensity i (fun v ↦ ENNReal.ofReal (Real.exp (-maxRingLogMassIncrement v)))
        ≤ENNReal.ofReal (1/Real.pi) ∧
      ENNReal.ofReal (1/Real.pi)≤
        originRingWeightedDensity i (fun v ↦ ENNReal.ofReal (Real.exp (maxRingLogMassIncrement v))) := by
  intro i
  rw [← ringGammaKacRiceDensity_at_zero hW hℓ hℓ₀,ringGammaKacRiceDensity_zero_eq,
    ← originRingWeightedDensity_one]
  let R (y : PinnedFreeCoordinates i) :=
    ringFiberBaseWeight i (y,0)*expectedInvariantJacobian 0 (ringFiberVector i y)
  have hR : Measurable R := measurable_originRingJacobianFactor hℓ₀ i
  unfold originRingWeightedDensity
  simp only [mul_one]
  rw [← lintegral_const_mul _ hR]
  refine ⟨?_,?_,?_⟩ <;> apply lintegral_mono_ae <;>
    filter_upwards [ae_restrict_mem (measurableSet_pinnedFreeDomain i)] with y hy
  · rw [mul_left_comm]
    exact mul_le_mul' le_rfl (originFiber_compare hW hℓ i y hy).1
  · rw [mul_assoc,mul_comm (expectedInvariantJacobian _ _)]
    exact mul_le_mul' le_rfl (originFiber_compare hW hℓ i y hy).2.1
  · rw [mul_assoc,mul_comm (expectedInvariantJacobian _ _)]
    exact mul_le_mul' le_rfl (originFiber_compare hW hℓ i y hy).2.2

theorem finiteRingDensity_at_zero_le (hW : 0<W) (hℓ : 4≤ℓ) :
    (finiteRingDensity W ℓ 0).toReal≤3/Real.pi := by
  let hℓ₀ : 0<ℓ := by omega
  let i := firstBandSite hW hℓ₀
  have h := (originRingWeightedDensity_compare hW hℓ hℓ₀).1
  change ENNReal.ofReal (1/3)*ringKacRiceDensity i 0≤ENNReal.ofReal (1/Real.pi) at h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by positivity)] at hr
  rw [congrFun (finiteRingDensity_toReal_eq_ringKacRiceDensity hW hℓ i) 0]
  rw [show 3/Real.pi=3*(1/Real.pi) by ring]
  linarith only [hr]

end NHBandPoisson
