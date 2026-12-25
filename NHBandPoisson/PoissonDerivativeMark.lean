module

public import NHBandPoisson.PoissonSingleRowWeight

/-! Recover the conditional normalized derivative from the diagonal
projector weight on the Gaussian row slice. The identity holds with
total inverses even when the derivative vanishes. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probePinParameter_eq (i : Site W n) (p : probeOpenExterior i)
    (x : OpenRowColumns i → ℂ) (u : ℂ)
    (hm : (principalMinor (shiftedBandMatrix (probeOpenBase i p) u) i).det ≠ 0) :
    pinSpectralParameter (probeOpenMatrix i p x) i u =
      u - gaussianRowAction (probeOpenValue i p u) x := by
  let A := probeOpenBase i p
  let X := probeOpenMatrix i p x
  have hX : (principalMinor (shiftedBandMatrix X u) i).det ≠ 0 := by
    rwa [show principalMinor (shiftedBandMatrix X u) i = _ from
      shiftedPrincipalMinor_addGaussianRow A u i (probeOpenEmbedding i) x]
  have hA : pinnedRowResidual A u i = -u := by
    rw [pinnedRowResidual_eq_action_sub]
    simp [A,probeOpenBase,assembleBoxRowExterior,Matrix.mulVec,dotProduct]
  have hx : pinDiagonalChart X i u = u - gaussianRowAction (probeOpenValue i p u) x := by
    change -pinnedRowResidual (addGaussianRow A i (probeOpenEmbedding i) x) u i = _
    rw [pinnedRowResidual_addGaussianRow,hA]
    change -(gaussianRowAction (probeOpenValue i p u) x + -u) = _
    abel
  symm
  apply (isRoot_addPinDiagonal_iff_eq_parameter X i u _
    ((eval_principalMinor_charpoly_ne_zero_iff X i u).mpr hX)).mp
  change (addPinDiagonal X i _).charpoly.eval u = 0
  rw [eval_charpoly_eq_det_neg_shifted,Matrix.det_neg,det_shifted_addPinDiagonal_eq_chart _ _ _ _ hX,
    hx,sub_self,zero_mul,mul_zero]

theorem probePinned_derivative (i : Site W n) (p : probeOpenExterior i)
    (x : OpenRowColumns i → ℂ) (u : ℂ)
    (hm : (principalMinor (shiftedBandMatrix (probeOpenBase i p) u) i).det ≠ 0)
    (hx : gaussianRowAction (probeOpenValue i p u) x = u) :
    let X := probeOpenMatrix i p x
    X.charpoly.derivative.eval u / (principalMinor X i).charpoly.eval u =
      1 - gaussianRowAction (probeOpenDerivative i p u) x := by
  intro X
  have hX : (principalMinor (shiftedBandMatrix X u) i).det ≠ 0 := by
    rwa [show principalMinor (shiftedBandMatrix X u) i = _ from
      shiftedPrincipalMinor_addGaussianRow (probeOpenBase i p) u i (probeOpenEmbedding i) x]
  have hn := (eval_principalMinor_charpoly_ne_zero_iff X i u).mpr hX
  have hroot : (addPinDiagonal X i 0).charpoly.IsRoot u := by
    rw [isRoot_addPinDiagonal_iff_eq_parameter _ _ _ _ hn,probePinParameter_eq i p x u hm,hx,sub_self]
  have h := hasDerivAt_pinSpectralParameter X i hn hroot
  rw [show addPinDiagonal X i 0 = X by simp [addPinDiagonal]] at h
  refine h.unique (((hasDerivAt_id u).sub
    (hasDerivAt_pinnedPencilAction (probeOpenBase i p) i (probeOpenEmbedding i) x u hm)).congr_of_eventuallyEq ?_)
  filter_upwards [(analyticAt_shiftedPrincipalMinor_det (probeOpenBase i p) i u).continuousAt.eventually_ne hm]
    with w hw
  exact probePinParameter_eq i p x w hw

def probeInverseRootMark (i : Site W n) (q : ℂ × BandMatrix W n) :=
  (Real.sqrt (poissonOpenMark q.2 q.1 i))⁻¹

theorem measurable_probeInverseRootMark (i : Site W n) : Measurable (probeInverseRootMark i) := by
  have h := (measurable_gaussianRowSpectralMark i (probeOpenEmbedding i)).comp measurable_swap
  have hm : Measurable fun q : ℂ × BandMatrix W n ↦ poissonOpenMark q.2 q.1 i := by
    simpa only [Function.comp_def,Prod.swap,poissonOpenMark,probeOpenEmbedding] using h.ennreal_toReal
  exact hm.sqrt.inv

theorem probeInverseRootMark_on_slice (i : Site W n) (p : probeOpenExterior i) (u : ℂ)
    (hm : (principalMinor (shiftedBandMatrix (probeOpenBase i p) u) i).det ≠ 0)
    (y : OpenRowColumns i → ℂ) :
    let a := probeOpenValue i p u
    let x := gaussianRowAtAction a u y
    probeInverseRootMark i (u,probeOpenMatrix i p x) =
      ‖gaussianRowAction (probeOpenDerivative i p u) x - 1‖ /
        probeGaussianScale (probeOpenVariance W) a := by
  intro a x
  let X := probeOpenMatrix i p x
  have hnorm : 0 < ∑ j, ‖a j‖ ^ 2 := by
    let j : OpenRowColumns i := ⟨i,Or.inl rfl⟩
    have hj : a j = 1 := pinnedRowCandidate_at_pin _ _ _
    apply Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    exact ⟨j,Finset.mem_univ _,by simp [hj]⟩
  have hx : gaussianRowAction a x = u := by
    unfold x gaussianRowAtAction
    rw [gaussianRowAction_add,gaussianRowAction_residual a y hnorm,gaussianRowAction_lift a u hnorm,zero_add]
  have he : pinDiagonalResidueWeight X i u =
      ‖gaussianRowAction (probeOpenDerivative i p u) x - 1‖⁻¹ ^ 2 := by
    rw [pinDiagonalResidueWeight,← inv_div, norm_inv,probePinned_derivative i p x u hm hx,norm_sub_rev]
  have hv : gaussianRowSpectralVariance (probeOpenVariance W) X u i (probeOpenEmbedding i) =
      probeGaussianScale (probeOpenVariance W) a ^ 2 := by
    rw [probeGaussianScale_sq]
    exact gaussianRowSpectralVariance_addGaussianRow _ (probeOpenBase i p) _ _ _ x
  change (Real.sqrt (ENNReal.toReal (ENNReal.ofReal (pinDiagonalResidueWeight X i u) *
    ENNReal.ofReal (gaussianRowSpectralVariance (probeOpenVariance W) X u i (probeOpenEmbedding i)))))⁻¹ = _
  rw [hv,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),
    Real.sqrt_sq (probeGaussianScale_nonneg _ _),mul_inv,inv_inv,div_eq_mul_inv]

end NHBandPoisson

