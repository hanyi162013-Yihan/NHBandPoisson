module

public import NHBandPoisson.PinnedSpectralCoordinate
public import NHBandPoisson.GaussianHolomorphicDisk

/-! The one-point ring density as a positive mixture of holomorphic
fiber determinants with a Gaussian cost. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev RingEigenlineFiber (i : Site W ℓ) := PinnedFreeCoordinates i × BandRows W ℓ

def pinnedFreeDomain (i : Site W ℓ) : Set (PinnedFreeCoordinates i) :=
  {y | (pinnedSpectralCoordinate i).symm (0,y)∈pinnedDomain i}

theorem measurableSet_pinnedFreeDomain (i : Site W ℓ) : MeasurableSet (pinnedFreeDomain i) :=
  (measurableSet_pinnedDomain i).preimage ((pinnedSpectralCoordinate i).symm.measurable.comp
    (measurable_const.prodMk measurable_id))

noncomputable def ringFiberMeasure (i : Site W ℓ) : Measure (RingEigenlineFiber i) :=
  (volume.restrict (pinnedFreeDomain i)).prod (rowsLaw W ℓ)

instance (i : Site W ℓ) : SFinite (ringFiberMeasure i) := by
  let : SigmaFinite (volume : Measure (PinnedFreeCoordinates i)) := by
    change SigmaFinite (Measure.pi (fun _ : {j : Site W ℓ // j≠i} ↦ (volume : Measure ℂ)))
    infer_instance
  let ν := (volume : Measure (PinnedFreeCoordinates i)).restrict (pinnedFreeDomain i)
  have hν : SigmaFinite ν := Restrict.sigmaFinite _ _
  have hρ : SigmaFinite (rowsLaw W ℓ) := inferInstance
  let : SFinite ν := inferInstance
  let : SFinite (rowsLaw W ℓ) := inferInstance
  change SFinite (ν.prod (rowsLaw W ℓ))
  exact Measure.prod.instSFinite

noncomputable def ringFiberVector (i : Site W ℓ) (y : PinnedFreeCoordinates i) : BandVector W ℓ :=
  pinnedVector i ((pinnedSpectralCoordinate i).symm (0,y))

theorem measurable_ringFiberVector (i : Site W ℓ) : Measurable (ringFiberVector i) :=
  (continuous_pinnedVector i).measurable.comp ((pinnedSpectralCoordinate i).symm.measurable.comp
    (measurable_const.prodMk measurable_id))

theorem pinnedVector_symm_spectral_eq_ringFiberVector (i : Site W ℓ) (z : ℂ) (y : PinnedFreeCoordinates i) :
    pinnedVector i ((pinnedSpectralCoordinate i).symm (z,y))=ringFiberVector i y := by
  rw [pinnedSpectralCoordinate_symm_eq_update,pinnedVector_update_at_pin]
  rfl

theorem measurePreserving_pinnedSpectralCoordinate_restrict (i : Site W ℓ) :
    MeasurePreserving (pinnedSpectralCoordinate i) (volume.restrict (pinnedDomain i))
      ((volume : Measure ℂ).prod (volume.restrict (pinnedFreeDomain i))) := by
  let T := (univ : Set ℂ) ×ˢ pinnedFreeDomain i
  let e := pinnedSpectralCoordinate i
  have hT : MeasurableSet T := MeasurableSet.univ.prod (measurableSet_pinnedFreeDomain i)
  have hD : pinnedDomain i=e ⁻¹' T := by
    have hDom (p : ℂ × PinnedFreeCoordinates i) : e.symm p∈pinnedDomain i ↔ p∈T := by
      obtain ⟨z,y⟩ := p
      rw [pinnedDomain,mem_ofPred_eq]
      change (∀ j, pinnedVector i ((pinnedSpectralCoordinate i).symm (z,y)) j≠0) ↔ (z,y)∈T
      rw [pinnedVector_symm_spectral_eq_ringFiberVector]
      simp only [T,mem_prod,mem_univ,true_and]
      rfl
    ext x
    change x∈pinnedDomain i ↔ e x∈T
    simpa only [e.symm_apply_apply] using hDom (e x)
  refine ⟨e.measurable,?_⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure ℂ)),Measure.prod_restrict]
  ext S hS
  rw [Measure.map_apply e.measurable hS,Measure.restrict_apply (e.measurable hS),hD,
    ← preimage_inter,← Measure.map_apply e.measurable (hS.inter hT),
    (measurePreserving_pinnedSpectralCoordinate i).map_eq,Measure.restrict_apply hS]
  rfl

theorem measurable_rowActionDensity_joint :
    Measurable (fun p : BandVector W ℓ × BandVector W ℓ ↦ rowActionDensity p.1 p.2) := by
  unfold rowActionDensity circularGaussianDensity rowComponentVariance gaussianPDF gaussianPDFReal
  fun_prop

noncomputable def ringFiberBaseWeight (i : Site W ℓ) (p : RingEigenlineFiber i) : ℝ≥0∞ :=
  ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*rowActionDensity (ringFiberVector i p.1) 0

theorem measurable_ringFiberBaseWeight (i : Site W ℓ) : Measurable (ringFiberBaseWeight i) :=
  (measurable_rowActionDensity_joint.comp (((measurable_ringFiberVector i).comp measurable_fst).prodMk
    measurable_const)).const_mul _

noncomputable def ringFiberJacobian (i : Site W ℓ) (p : RingEigenlineFiber i) (z : ℂ) : ℂ :=
  let v := ringFiberVector i p.1
  (pinnedResidualJacobianMatrix (conditionedMatrix v (z • v) p.2) i
    ((pinnedSpectralCoordinate i).symm (z,p.1))).det

theorem differentiable_ringFiberJacobian (i : Site W ℓ) (p : RingEigenlineFiber i) :
    Differentiable ℂ (ringFiberJacobian i p) := by
  let x := (pinnedSpectralCoordinate i).symm (0,p.1)
  let v := pinnedVector i x
  have he : ringFiberJacobian i p=(fun z ↦ (pinnedResidualJacobianMatrix
      (conditionedMatrix v (z • v) p.2) i (Function.update x i z)).det) := by
    funext z
    change (pinnedResidualJacobianMatrix (conditionedMatrix v (z • v) p.2) i
      ((pinnedSpectralCoordinate i).symm (z,p.1))).det=_
    rw [pinnedSpectralCoordinate_symm_eq_update]
  rw [he]
  exact differentiable_det_conditioned_pinnedResidualJacobian i x p.2

set_option maxHeartbeats 650000 in
theorem measurable_ringFiberJacobian_joint (i : Site W ℓ) :
    Measurable (fun p : RingEigenlineFiber i × ℂ ↦ ringFiberJacobian i p.1 p.2) := by
  let v (p : RingEigenlineFiber i × ℂ) := ringFiberVector i p.1.1
  let s (p : RingEigenlineFiber i × ℂ) := p.2 • v p
  let x (p : RingEigenlineFiber i × ℂ) := (pinnedSpectralCoordinate i).symm (p.2,p.1.1)
  have hv : Measurable v := (measurable_ringFiberVector i).comp measurable_fst.fst
  have hs : Measurable s := measurable_snd.smul hv
  have hx : Measurable x := (pinnedSpectralCoordinate i).symm.measurable.comp
    (measurable_snd.prodMk measurable_fst.fst)
  let T (p : RingEigenlineFiber i × ℂ) : (BandVector W ℓ × BandVector W ℓ) × BandRows W ℓ :=
    ((v p,s p),p.1.2)
  let D (p : (BandVector W ℓ × BandVector W ℓ) × BandRows W ℓ) :=
    conditionedMatrix p.1.1 p.1.2 p.2
  have hT : Measurable T := (hv.prodMk hs).prodMk measurable_fst.snd
  have hD : Measurable D := measurable_conditionedMatrix_joint
  let J (p : BandMatrix W ℓ × BandVector W ℓ) := (pinnedResidualJacobianMatrix p.1 i p.2).det
  have hJ : Measurable J := (continuous_pinnedResidualJacobianMatrix i).matrix_det.measurable
  change Measurable (J ∘ fun p ↦ (D (T p),x p))
  exact hJ.comp ((hD.comp hT).prodMk hx)

noncomputable def ringFiberCost (i : Site W ℓ) (p : RingEigenlineFiber i) : ℝ :=
  ringFiberSpectralCost (ringFiberVector i p.1)

theorem measurable_ringFiberCost (i : Site W ℓ) : Measurable (ringFiberCost i) :=
  measurable_ringFiberSpectralCost.comp ((measurable_ringFiberVector i).comp measurable_fst)

theorem ringFiberCost_nonneg (i : Site W ℓ) (p : RingEigenlineFiber i) : 0≤ringFiberCost i p :=
  ringFiberSpectralCost_nonneg _

theorem ringFiberCost_le (i : Site W ℓ) (p : RingEigenlineFiber i) :
    ringFiberCost i p≤3*((W*ℓ:ℕ):ℝ) :=
  ringFiberSpectralCost_le _

noncomputable def ringKacRiceDensity (i : Site W ℓ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ p, ringFiberBaseWeight i p*
    ENNReal.ofReal (gaussianHolomorphicWeight (ringFiberCost i p) (ringFiberJacobian i p) z)
    ∂ringFiberMeasure i

theorem measurable_ringKacRiceDensity (i : Site W ℓ) : Measurable (ringKacRiceDensity i) := by
  let F (p : ℂ × RingEigenlineFiber i) :=
    ringFiberBaseWeight i p.2*
      ENNReal.ofReal (gaussianHolomorphicWeight (ringFiberCost i p.2) (ringFiberJacobian i p.2) p.1)
  have hA := (measurable_ringFiberCost i).comp (measurable_snd : Measurable (Prod.snd : ℂ × RingEigenlineFiber i → _))
  have hJ := (measurable_ringFiberJacobian_joint i).comp measurable_swap
  have hF : Measurable F := ((measurable_ringFiberBaseWeight i).comp measurable_snd).mul
    (ENNReal.measurable_ofReal.comp ((hA.neg.mul (measurable_fst.norm.pow_const (2:ℕ))).exp.mul
      (hJ.norm.pow_const (2:ℕ))))
  exact hF.lintegral_prod_right'

end NHBandPoisson
