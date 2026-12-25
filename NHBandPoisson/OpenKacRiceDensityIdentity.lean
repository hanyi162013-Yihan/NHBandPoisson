module

public import NHBandPoisson.OpenKacRiceDensity
public import NHBandPoisson.BoxUnmarkedSpectralDensity

/-! Identify the open-path Kac–Rice mixture with the continuous
one-point density defined by the expected spectral measure. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem lintegral_finiteOpenDensity_mul_test_eq (hW : 0<W) (hℓ : 0<ℓ) (F : ℂ → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ z, finiteOpenDensity W ℓ z*F z) =
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ z, F z ∂expectedSpectrum (openMatrixLaw W ℓ)) := by
  rw [openMatrixLaw_eq_map_independentTraceShift hW hℓ,
    lintegral_expectedSpectrum_scalarShift _ (traceShiftVariance_pos hW hℓ) hF]
  unfold finiteOpenDensity
  simp_rw [mul_assoc]
  exact lintegral_const_mul _ ((measurable_gaussianSpectrumDensity _ _).mul hF)

set_option maxHeartbeats 1100000 in
theorem ae_finiteOpenDensity_eq_openKacRiceDensity (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) :
    finiteOpenDensity W ℓ =ᵐ[(volume : Measure ℂ)] openKacRiceDensity i := by
  apply ae_eq_of_lintegral_mul_spectralTest_eq ((measurable_gaussianSpectrumDensity _ _).const_mul _)
    (measurable_openKacRiceDensity i)
  intro F hF
  let e := pinnedSpectralCoordinate i
  let ν := (volume : Measure (PinnedFreeCoordinates i)).restrict (pinnedFreeDomain i)
  let n := ((W*ℓ:ℕ):ℝ≥0∞)
  let K (x : BandVector W ℓ) :=
    ∫⁻ b, ENNReal.ofReal (‖openProjectiveJacobian i x b‖^2) ∂openKernelRowsLaw W ℓ
  let A (x : BandVector W ℓ) := openProjectiveActionWeight (pinnedVector i x) (x i)*K x
  let V := openKacRiceIntegrand i
  have hKMeas : Measurable K :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_openProjectiveJacobian_joint i).norm.pow_const (2:ℕ))).lintegral_prod_right'
  have hA : Measurable A := by
    have hT : Measurable (fun x : BandVector W ℓ ↦ (pinnedVector i x,x i)) :=
      (continuous_pinnedVector i).measurable.prodMk (measurable_pi_apply i)
    exact (measurable_openProjectiveActionWeight.comp hT).mul hKMeas
  have hX : Measurable (fun x : BandVector W ℓ ↦ A x*F (x i)) := hA.mul (hF.comp (measurable_pi_apply i))
  have hK := lintegral_open_eigenvalue_kacRice hW i hF
  change (∫⁻ w, F w ∂expectedSpectrum (openMatrixLaw W ℓ))=
    ∫⁻ x in pinnedDomain i, A x*F (x i) at hK
  have hMP := (measurePreserving_pinnedSpectralCoordinate_restrict i).symm e
  have hAB : Measurable (fun p : ℂ × PinnedFreeCoordinates i ↦
      A (e.symm p)*F ((e.symm p) i)) := hX.comp e.symm.measurable
  have hVJoint : Measurable (fun p : OpenEigenlineFiber i × ℂ ↦ V p.2 p.1) :=
    measurable_openKacRiceIntegrand i
  have hV (z : ℂ) : Measurable (V z) := by
    let T (p : OpenEigenlineFiber i) : OpenEigenlineFiber i × ℂ := (p,z)
    have hT : Measurable T := measurable_id.prodMk measurable_const
    change Measurable ((fun p : OpenEigenlineFiber i × ℂ ↦ V p.2 p.1) ∘ T)
    exact hVJoint.comp hT
  have hPoint (z : ℂ) (y : PinnedFreeCoordinates i) (hy : y∈pinnedFreeDomain i) :
      n⁻¹*(A (e.symm (z,y))*F ((e.symm (z,y)) i))=(∫⁻ b, V z (y,b) ∂openKernelRowsLaw W ℓ)*F z := by
    let v := ringFiberVector i y
    let P := openProjectiveActionWeight v 0
    let Q := ENNReal.ofReal (Real.exp (-openFiberSpectralCost v*‖z‖^2))
    let K (b : OpenKernelRows W ℓ) := ENNReal.ofReal (‖openFiberJacobian i (y,b) z‖^2)
    have hv : ∀ j, v j≠0 := hy
    have hPin : (e.symm (z,y)) i=z := pinnedSpectralCoordinate_symm_pin i z y
    have hVec : pinnedVector i (e.symm (z,y))=v := pinnedVector_symm_spectral_eq_ringFiberVector i z y
    have hAeq : A (e.symm (z,y))=(P*Q)*(∫⁻ b, K b ∂openKernelRowsLaw W ℓ) := by
      unfold A
      rw [hVec,hPin,openProjectiveActionWeight_eq_gaussian_cost hW v hv]
      rfl
    have hMeas : Measurable K := (ENNReal.measurable_ofReal.comp ((((measurable_openFiberJacobian_joint i).comp
      (((measurable_const.prodMk measurable_id).prodMk measurable_const) :
        Measurable (fun b : OpenKernelRows W ℓ ↦ ((y,b),z)))).norm).pow_const (2:ℕ)))
    have hVeq (b : OpenKernelRows W ℓ) : V z (y,b)=(n⁻¹*P*Q)*K b := by
      change (n⁻¹*P)*ENNReal.ofReal (Real.exp (-openFiberSpectralCost v*‖z‖^2)*
        ‖openFiberJacobian i (y,b) z‖^2)=(n⁻¹*P*Q)*K b
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      unfold Q K
      ac_rfl
    rw [hAeq,hPin]
    simp_rw [hVeq,lintegral_const_mul _ hMeas]
    ac_rfl
  change (∫⁻ z, finiteOpenDensity W ℓ z*F z)=(∫⁻ z, openKacRiceDensity i z*F z)
  rw [lintegral_finiteOpenDensity_mul_test_eq hW hℓ F hF,
    hK,← hMP.lintegral_comp hX,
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
    _ = ∫⁻ y, (∫⁻ b, V z (y,b) ∂openKernelRowsLaw W ℓ)*F z ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hAE] with y hy
      exact hR y hy
    _ = _ := by
      have hIntegral : Measurable (fun y : PinnedFreeCoordinates i ↦ ∫⁻ b, V z (y,b) ∂openKernelRowsLaw W ℓ) :=
        (hV z).lintegral_prod_right' (ν := openKernelRowsLaw W ℓ)
      rw [lintegral_mul_const _ hIntegral]
      change (∫⁻ y, ∫⁻ b, V z (y,b) ∂openKernelRowsLaw W ℓ ∂ν)*F z=
        (∫⁻ p, V z p ∂ν.prod (openKernelRowsLaw W ℓ))*F z
      rw [lintegral_prod _ (hV z).aemeasurable]

end NHBandPoisson
