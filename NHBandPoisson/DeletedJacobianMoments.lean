module

public import NHBandPoisson.SpectralVariancePerturbation
public import NHBandPoisson.JacobianMoments

/-! Deleting a row and the spectral column preserves the independence
of the retained rows. The mixed minor moment is their squared cofactor. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem measurePreserving_restrictJacobianRows (r : Site W ℓ) :
    MeasurePreserving (fun y : BandRows W ℓ ↦ fun i : {i : Site W ℓ // i≠r} ↦ y i.val)
      (rowsLaw W ℓ) (Measure.pi (fun i : {i : Site W ℓ // i≠r} ↦
        Measure.pi (fun _ : RowSupport i.val ↦ entryLaw W))) := by
  let ν (i : Site W ℓ) := Measure.pi (fun _ : RowSupport i ↦ entryLaw W)
  let I := {i : Site W ℓ // i≠r}
  have hm (i : I) : Measurable (fun y : BandRows W ℓ ↦ y i.val) := measurable_pi_apply _
  refine ⟨measurable_pi_iff.mpr hm,?_⟩
  have hInd : iIndepFun (fun i (y : BandRows W ℓ) ↦ y i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h := (hInd.precomp (Subtype.val_injective : Function.Injective (Subtype.val : I → Site W ℓ))).map_fun_eq_pi_map
    (fun j ↦ (hm j).aemeasurable)
  change (Measure.pi ν).map (fun y : BandRows W ℓ ↦ fun i : I ↦ y i.val)=Measure.pi (fun i : I ↦ ν i.val)
  rw [h]
  congr 1
  funext i
  rw [Measure.pi_map_eval]
  have hν (j : Site W ℓ) : IsProbabilityMeasure (ν j) := by unfold ν; infer_instance
  simp

noncomputable def deletedPinnedResidualJacobian (i r : Site W ℓ) (x : BandVector W ℓ) (y : BandRows W ℓ) :
    Matrix {j : Site W ℓ // j≠r} {j : Site W ℓ // j≠r} ℂ :=
  let A := conditionedMatrix (pinnedVector i x) (x i • pinnedVector i x) y
  let c (j : {j : Site W ℓ // j≠r}) := Equiv.swap r i j.val
  (pinnedResidualJacobianMatrix A i x).submatrix Subtype.val c

set_option maxHeartbeats 750000 in
private theorem deletedPinnedResidualJacobian_secondMoment (i r : Site W ℓ) (x : BandVector W ℓ) :
    Integrable (fun y ↦ ‖(deletedPinnedResidualJacobian i r x y).det‖^2) (rowsLaw W ℓ) ∧
      (∫ y, ((‖(deletedPinnedResidualJacobian i r x y).det‖^2:ℝ):ℂ) ∂rowsLaw W ℓ)=
        determinantMoment (spectralDeletionMoments (jacobianRowSecondMoment i x) r i) := by
  let I := {j : Site W ℓ // j≠r}
  let ν (j : I) := Measure.pi (fun _ : RowSupport j.val ↦ entryLaw W)
  let R : BandRows W ℓ → (j : I) → RowSupport j.val → ℂ := fun y j ↦ y j.val
  let c (j : I) := Equiv.swap r i j.val
  let f (j : I) (y : RowSupport j.val → ℂ) (k : I) :=
    gaussianRowAction (jacobianRowCoefficients i x j.val (c k)) y+jacobianRowMean i x j.val (c k)
  let N (y : ∀ j : I, RowSupport j.val → ℂ) : Matrix I I ℂ := Matrix.of fun j k ↦ f j (y j) k
  let F (y : ∀ j : I, RowSupport j.val → ℂ) : ℂ := ((‖(N y).det‖^2:ℝ):ℂ)
  have hMP : MeasurePreserving R (rowsLaw W ℓ) (Measure.pi ν) := measurePreserving_restrictJacobianRows r
  have hC : Continuous N := by
    refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
    exact (((continuous_gaussianRowAction _).comp (continuous_apply j)).add_const _)
  have hF : Continuous F := Complex.continuous_ofReal.comp (hC.matrix_det.norm.pow 2)
  have hN (y : BandRows W ℓ) : deletedPinnedResidualJacobian i r x y=N (R y) := by
    apply Matrix.ext
    intro j k
    exact conditioned_pinnedResidualJacobianMatrix_apply i x y j.val (c k)
  have hI (j k l : I) : Integrable (fun y ↦ f j y k*conj (f j y l)) (ν j) :=
    integrable_gaussianRowAffine_mul_conj _ _ _ _ _
  constructor
  · simp_rw [hN]
    exact hMP.integrable_comp_of_integrable (integrable_norm_det_sq_of_integrable_rowMoments ν f hI)
  simp_rw [hN]
  change (∫ y, F (R y) ∂rowsLaw W ℓ)=_
  rw [← integral_map hMP.measurable.aemeasurable hF.aestronglyMeasurable,hMP.map_eq]
  unfold F N
  rw [integral_norm_det_sq_eq_determinantMoment ν f hI]
  congr 1
  funext j
  apply Matrix.ext
  intro k l
  change (∫ y, f j y k*conj (f j y l) ∂ν j)=jacobianRowSecondMoment i x j.val (c k) (c l)
  simp only [f,ν,entryLaw_eq_circularGaussian,integral_gaussianRowAffine_mul_conj,
    jacobianRowSecondMoment,Matrix.of_apply,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem integrable_deletedPinnedResidualJacobian_norm_sq (i r : Site W ℓ) (x : BandVector W ℓ) :
    Integrable (fun y ↦ ‖(deletedPinnedResidualJacobian i r x y).det‖^2) (rowsLaw W ℓ) :=
  (deletedPinnedResidualJacobian_secondMoment i r x).1

theorem integral_deletedPinnedResidualJacobian_eq_determinantMoment (i r : Site W ℓ) (x : BandVector W ℓ) :
    (∫ y, ((‖(deletedPinnedResidualJacobian i r x y).det‖^2:ℝ):ℂ) ∂rowsLaw W ℓ)=
      determinantMoment (spectralDeletionMoments (jacobianRowSecondMoment i x) r i) :=
  (deletedPinnedResidualJacobian_secondMoment i r x).2

end NHBandPoisson
