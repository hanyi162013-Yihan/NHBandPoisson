module

public import NHBandPoisson.RingKacRiceDensity

/-! Identify the holomorphic fiber mixture with the previously
constructed per-site spectral density. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 650000 in
private theorem measurable_expectedPinnedSquaredJacobian (i : Site W ℓ) :
    Measurable (expectedPinnedSquaredJacobian i) := by
  let v (p : BandVector W ℓ × BandRows W ℓ) := pinnedVector i p.1
  let s (p : BandVector W ℓ × BandRows W ℓ) := p.1 i • v p
  have hv : Measurable v := (continuous_pinnedVector i).measurable.comp measurable_fst
  have hs : Measurable s := (measurable_pi_apply i |>.comp measurable_fst).smul hv
  let T (p : BandVector W ℓ × BandRows W ℓ) : (BandVector W ℓ × BandVector W ℓ) × BandRows W ℓ :=
    ((v p,s p),p.2)
  let D (p : (BandVector W ℓ × BandVector W ℓ) × BandRows W ℓ) :=
    conditionedMatrix p.1.1 p.1.2 p.2
  let J (p : BandMatrix W ℓ × BandVector W ℓ) := (pinnedResidualJacobianMatrix p.1 i p.2).det
  have hT : Measurable T := (hv.prodMk hs).prodMk measurable_snd
  have hD : Measurable D := measurable_conditionedMatrix_joint
  have hJ : Measurable J := (continuous_pinnedResidualJacobianMatrix i).matrix_det.measurable
  have hA : Measurable (fun p : BandVector W ℓ × BandRows W ℓ ↦ J (D (T p),p.1)) :=
    hJ.comp ((hD.comp hT).prodMk measurable_fst)
  exact (ENNReal.measurable_ofReal.comp (hA.norm.pow_const (2:ℕ))).lintegral_prod_right'

private theorem measurable_ringKacRiceIntegrand (i : Site W ℓ) :
    Measurable (fun p : RingEigenlineFiber i × ℂ ↦ ringFiberBaseWeight i p.1*
      ENNReal.ofReal (gaussianHolomorphicWeight (ringFiberCost i p.1) (ringFiberJacobian i p.1) p.2)) := by
  let a (p : RingEigenlineFiber i × ℂ) := ringFiberCost i p.1
  have ha : Measurable a := (measurable_ringFiberCost i).comp measurable_fst
  exact ((measurable_ringFiberBaseWeight i).comp measurable_fst).mul
    (ENNReal.measurable_ofReal.comp
      ((ha.neg.mul (measurable_snd.norm.pow_const (2:ℕ))).exp.mul
        ((measurable_ringFiberJacobian_joint i).norm.pow_const (2:ℕ))))

set_option maxHeartbeats 1100000 in
theorem ae_finiteRingDensity_eq_ringKacRiceDensity (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    finiteRingDensity W ℓ =ᵐ[(volume : Measure ℂ)] ringKacRiceDensity i := by
  apply ae_eq_of_lintegral_mul_spectralTest_eq ((measurable_gaussianSpectrumDensity _ _).const_mul _)
    (measurable_ringKacRiceDensity i)
  intro F hF
  let e := pinnedSpectralCoordinate i
  let ν := (volume : Measure (PinnedFreeCoordinates i)).restrict (pinnedFreeDomain i)
  let n := ((W*ℓ:ℕ):ℝ≥0∞)
  let A (x : BandVector W ℓ) := rowActionDensity (pinnedVector i x) (x i • pinnedVector i x)*
    expectedPinnedSquaredJacobian i x
  let V (z : ℂ) (p : RingEigenlineFiber i) := ringFiberBaseWeight i p*
    ENNReal.ofReal (gaussianHolomorphicWeight (ringFiberCost i p) (ringFiberJacobian i p) z)
  have hA : Measurable A := by
    let v := pinnedVector i
    have hv : Measurable v := (continuous_pinnedVector i).measurable
    have hs : Measurable (fun x : BandVector W ℓ ↦ x i • v x) := (measurable_pi_apply i).smul hv
    exact (measurable_rowActionDensity_joint.comp (hv.prodMk hs)).mul (measurable_expectedPinnedSquaredJacobian i)
  have hX : Measurable (fun x : BandVector W ℓ ↦ A x*F (x i)) := hA.mul (hF.comp (measurable_pi_apply i))
  have hChartTest : Measurable (fun x : BandVector W ℓ ↦ F (x i)) :=
    hF.comp (measurable_pi_apply i)
  have hK := lintegral_countingMeasure_pinnedCoordinates_kacRice hW hℓ i hChartTest
  simp only [pinnedCoordinates_at_pin] at hK
  change (∫⁻ p : EigenpairMark W ℓ, F p.1 ∂rightEigenpairCountingMeasure W ℓ)=
    ∫⁻ x in pinnedDomain i, A x*F (x i) at hK
  have hMP := (measurePreserving_pinnedSpectralCoordinate_restrict i).symm e
  have hAB : Measurable (fun p : ℂ × PinnedFreeCoordinates i ↦
      A (e.symm p)*F ((e.symm p) i)) := hX.comp e.symm.measurable
  have hVJoint : Measurable (fun p : RingEigenlineFiber i × ℂ ↦ V p.2 p.1) :=
    measurable_ringKacRiceIntegrand i
  have hV (z : ℂ) : Measurable (V z) := by
    let T (p : RingEigenlineFiber i) : RingEigenlineFiber i × ℂ := (p,z)
    have hT : Measurable T := measurable_id.prodMk measurable_const
    change Measurable ((fun p : RingEigenlineFiber i × ℂ ↦ V p.2 p.1) ∘ T)
    exact hVJoint.comp hT
  have hPoint (z : ℂ) (y : PinnedFreeCoordinates i) (hy : y∈pinnedFreeDomain i) :
      n⁻¹*(A (e.symm (z,y))*F ((e.symm (z,y)) i))=(∫⁻ b, V z (y,b) ∂rowsLaw W ℓ)*F z := by
    let v := ringFiberVector i y
    let P := rowActionDensity v 0
    let Q := ENNReal.ofReal (Real.exp (-ringFiberSpectralCost v*‖z‖^2))
    let K (b : BandRows W ℓ) := ENNReal.ofReal (‖ringFiberJacobian i (y,b) z‖^2)
    have hv : ∀ j, v j≠0 := hy
    have hMass := blockMass_pos_of_coords_ne_zero hW v hv
    have hPin : (e.symm (z,y)) i=z := pinnedSpectralCoordinate_symm_pin i z y
    have hVec : pinnedVector i (e.symm (z,y))=v := pinnedVector_symm_spectral_eq_ringFiberVector i z y
    have hAeq : A (e.symm (z,y))=(P*Q)*(∫⁻ b, K b ∂rowsLaw W ℓ) := by
      unfold A expectedPinnedSquaredJacobian
      rw [hVec,hPin,rowActionDensity_at_smul_eq_gaussian_cost (by omega) hW v hMass]
      rfl
    have hMeas : Measurable K := (ENNReal.measurable_ofReal.comp ((((measurable_ringFiberJacobian_joint i).comp
      (((measurable_const.prodMk measurable_id).prodMk measurable_const) :
        Measurable (fun b : BandRows W ℓ ↦ ((y,b),z)))).norm).pow_const (2:ℕ)))
    have hVeq (b : BandRows W ℓ) : V z (y,b)=(n⁻¹*P*Q)*K b := by
      change (n⁻¹*P)*ENNReal.ofReal (Real.exp (-ringFiberSpectralCost v*‖z‖^2)*
        ‖ringFiberJacobian i (y,b) z‖^2)=(n⁻¹*P*Q)*K b
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      unfold Q K
      ac_rfl
    rw [hAeq,hPin]
    simp_rw [hVeq,lintegral_const_mul _ hMeas]
    ac_rfl
  change (∫⁻ z, finiteRingDensity W ℓ z*F z)=(∫⁻ z, ringKacRiceDensity i z*F z)
  rw [lintegral_finiteRingDensity_mul_test_eq hW (by omega) F hF,
    ← lintegral_rightEigenpairCountingMeasure_fst hF,hK,← hMP.lintegral_comp hX,
    lintegral_prod _ hAB.aemeasurable]
  change n⁻¹*(∫⁻ z, ∫⁻ y, A (e.symm (z,y))*F ((e.symm (z,y)) i) ∂ν)=_
  rw [← lintegral_const_mul _ hAB.lintegral_prod_right']
  apply lintegral_congr
  intro z
  have hY : Measurable (fun y ↦ A (e.symm (z,y))*F ((e.symm (z,y)) i)) :=
    hAB.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hY]
  have hR (y : PinnedFreeCoordinates i) := hPoint z y
  have hAE : ∀ᵐ y ∂ν, y∈pinnedFreeDomain i := ae_restrict_mem (measurableSet_pinnedFreeDomain i)
  calc
    _ = ∫⁻ y, (∫⁻ b, V z (y,b) ∂rowsLaw W ℓ)*F z ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hAE] with y hy
      exact hR y hy
    _ = _ := by
      have hIntegral : Measurable (fun y : PinnedFreeCoordinates i ↦ ∫⁻ b, V z (y,b) ∂rowsLaw W ℓ) :=
        (hV z).lintegral_prod_right' (ν := rowsLaw W ℓ)
      rw [lintegral_mul_const _ hIntegral]
      change (∫⁻ y, ∫⁻ b, V z (y,b) ∂rowsLaw W ℓ ∂ν)*F z=
        (∫⁻ p, V z p ∂ν.prod (rowsLaw W ℓ))*F z
      rw [lintegral_prod _ (hV z).aemeasurable]

end NHBandPoisson
