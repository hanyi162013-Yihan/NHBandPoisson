module

public import NHBandPoisson.OpenFiberTranslation
public import NHBandPoisson.RingKacRiceDensity
public import NHBandPoisson.GaussianHolomorphicMixture

/-! The open-path one-point density as a positive mixture of entire
Jacobian squares with a Gaussian spectral factor. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

instance openKernelRowsLaw_probability : IsProbabilityMeasure (openKernelRowsLaw W ℓ) := by
  unfold openKernelRowsLaw
  infer_instance

abbrev OpenEigenlineFiber (i : Site W ℓ) := PinnedFreeCoordinates i × OpenKernelRows W ℓ

noncomputable def openFiberMeasure (i : Site W ℓ) : Measure (OpenEigenlineFiber i) :=
  (volume.restrict (pinnedFreeDomain i)).prod (openKernelRowsLaw W ℓ)

instance (i : Site W ℓ) : SFinite (openFiberMeasure i) := by
  let : SigmaFinite (volume : Measure (PinnedFreeCoordinates i)) := by
    change SigmaFinite (Measure.pi (fun _ : DeletedSite i ↦ (volume : Measure ℂ)))
    infer_instance
  let ν := (volume : Measure (PinnedFreeCoordinates i)).restrict (pinnedFreeDomain i)
  let : SigmaFinite ν := Restrict.sigmaFinite _ _
  let : SFinite ν := inferInstance
  let : SFinite (openKernelRowsLaw W ℓ) := inferInstance
  change SFinite (ν.prod (openKernelRowsLaw W ℓ))
  exact Measure.prod.instSFinite

set_option maxHeartbeats 850000 in
theorem measurable_openProjectiveConditionedMatrix_joint :
    Measurable (fun p : (BandVector W ℓ × ℂ) × OpenKernelRows W ℓ ↦
      openProjectiveConditionedMatrix p.1.1 p.1.2 p.2) := by
  let Y := (BandVector W ℓ × ℂ) × OpenKernelRows W ℓ
  let R (p : Y) : OpenKernelRows W ℓ := fun r ↦
    gaussianRowAtAction (openProjectiveRowCoefficients p.1.1 r) p.1.2 (p.2 r)
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro r
    let T (p : Y) : (OpenKernelActive r → ℂ) × ℂ × (OpenKernelActive r → ℂ) :=
      (openProjectiveRowCoefficients p.1.1 r,p.1.2,p.2 r)
    have hT : Measurable T :=
      ((measurable_openProjectiveRowCoefficients r).comp measurable_fst.fst).prodMk
        (measurable_fst.snd.prodMk ((measurable_pi_apply r).comp measurable_snd))
    change Measurable ((fun p : (OpenKernelActive r → ℂ) × ℂ × (OpenKernelActive r → ℂ) ↦
      gaussianRowAtAction p.1 p.2.1 p.2.2) ∘ T)
    exact measurable_gaussianRowAtAction_joint.comp hT
  exact continuous_assembleOpenKernelRowsFull.measurable.comp hR

set_option maxHeartbeats 850000 in
theorem measurable_openProjectiveJacobian_joint (i : Site W ℓ) :
    Measurable (fun p : BandVector W ℓ × OpenKernelRows W ℓ ↦ openProjectiveJacobian i p.1 p.2) := by
  let Y := BandVector W ℓ × OpenKernelRows W ℓ
  let T (p : Y) : (BandVector W ℓ × ℂ) × OpenKernelRows W ℓ :=
    ((pinnedVector i p.1,p.1 i),p.2)
  let R (p : (BandVector W ℓ × ℂ) × OpenKernelRows W ℓ) :=
    openProjectiveConditionedMatrix p.1.1 p.1.2 p.2
  let J (p : BandMatrix W ℓ × BandVector W ℓ) := (pinnedResidualJacobianMatrix p.1 i p.2).det
  have hR : Measurable R := measurable_openProjectiveConditionedMatrix_joint
  have hT : Measurable T :=
    (((continuous_pinnedVector i).measurable.comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd
  have hJ : Measurable J := (continuous_pinnedResidualJacobianMatrix i).matrix_det.measurable
  change Measurable (J ∘ fun p : Y ↦ (R (T p),p.1))
  exact hJ.comp ((hR.comp hT).prodMk measurable_fst)

noncomputable def openFiberBaseWeight (i : Site W ℓ) (p : OpenEigenlineFiber i) : ℝ≥0∞ :=
  ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*openProjectiveActionWeight (ringFiberVector i p.1) 0

theorem measurable_openFiberBaseWeight (i : Site W ℓ) : Measurable (openFiberBaseWeight i) :=
  (measurable_openProjectiveActionWeight.comp (((measurable_ringFiberVector i).comp measurable_fst).prodMk
    measurable_const)).const_mul _

noncomputable def openFiberJacobian (i : Site W ℓ) (p : OpenEigenlineFiber i) (z : ℂ) : ℂ :=
  openProjectiveJacobian i ((pinnedSpectralCoordinate i).symm (z,p.1)) p.2

theorem differentiable_openFiberJacobian (i : Site W ℓ) (p : OpenEigenlineFiber i) :
    Differentiable ℂ (openFiberJacobian i p) := by
  let x := (pinnedSpectralCoordinate i).symm (0,p.1)
  have he : openFiberJacobian i p=(fun z ↦ openProjectiveJacobian i (Function.update x i z) p.2) := by
    funext z
    unfold openFiberJacobian
    rw [pinnedSpectralCoordinate_symm_eq_update]
  rw [he]
  exact differentiable_openProjectiveJacobian i x p.2

set_option maxHeartbeats 800000 in
theorem measurable_openFiberJacobian_joint (i : Site W ℓ) :
    Measurable (fun p : OpenEigenlineFiber i × ℂ ↦ openFiberJacobian i p.1 p.2) := by
  let T (p : OpenEigenlineFiber i × ℂ) : BandVector W ℓ × OpenKernelRows W ℓ :=
    ((pinnedSpectralCoordinate i).symm (p.2,p.1.1),p.1.2)
  have hT : Measurable T := ((pinnedSpectralCoordinate i).symm.measurable.comp
    (measurable_snd.prodMk measurable_fst.fst)).prodMk measurable_fst.snd
  change Measurable ((fun p : BandVector W ℓ × OpenKernelRows W ℓ ↦ openProjectiveJacobian i p.1 p.2) ∘ T)
  exact (measurable_openProjectiveJacobian_joint i).comp hT

noncomputable def openFiberCost (i : Site W ℓ) (p : OpenEigenlineFiber i) : ℝ :=
  openFiberSpectralCost (ringFiberVector i p.1)

theorem measurable_openFiberCost (i : Site W ℓ) : Measurable (openFiberCost i) :=
  measurable_openFiberSpectralCost.comp ((measurable_ringFiberVector i).comp measurable_fst)

noncomputable def openKacRiceIntegrand (i : Site W ℓ) (z : ℂ) (p : OpenEigenlineFiber i) : ℝ≥0∞ :=
  openFiberBaseWeight i p*
    ENNReal.ofReal (gaussianHolomorphicWeight (openFiberCost i p) (openFiberJacobian i p) z)

theorem measurable_openKacRiceIntegrand (i : Site W ℓ) :
    Measurable (fun p : OpenEigenlineFiber i × ℂ ↦ openKacRiceIntegrand i p.2 p.1) := by
  let a (p : OpenEigenlineFiber i × ℂ) := openFiberCost i p.1
  have ha : Measurable a := (measurable_openFiberCost i).comp measurable_fst
  exact ((measurable_openFiberBaseWeight i).comp measurable_fst).mul
    (ENNReal.measurable_ofReal.comp
      ((ha.neg.mul (measurable_snd.norm.pow_const (2:ℕ))).exp.mul
        ((measurable_openFiberJacobian_joint i).norm.pow_const (2:ℕ))))

noncomputable def openKacRiceDensity (i : Site W ℓ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ p, openKacRiceIntegrand i z p ∂openFiberMeasure i

theorem measurable_openKacRiceDensity (i : Site W ℓ) : Measurable (openKacRiceDensity i) :=
  measurable_gaussianHolomorphicMixture (openFiberMeasure i) (measurable_openFiberBaseWeight i)
    (measurable_openFiberCost i) (measurable_openFiberJacobian_joint i)

end NHBandPoisson
