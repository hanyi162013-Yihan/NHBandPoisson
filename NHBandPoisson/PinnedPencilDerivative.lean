module

public import NHBandPoisson.ResolventPencilDerivative

/-! The pinned row chart expresses the derivative numerator as a
Gaussian action with a certified nonzero contribution at the pin. -/

@[expose] public section

open Filter Set
open scoped Topology Matrix BigOperators NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

theorem analyticAt_shiftedPrincipalMinor_det (A : BandMatrix W ℓ) (i : Site W ℓ) (z : ℂ) :
    AnalyticAt ℂ (fun w ↦ (principalMinor (shiftedBandMatrix A w) i).det) z := by
  let p := ((shiftedPolynomialMatrix A).submatrix
    (fun j : DeletedSite i ↦ j.val) (fun j : DeletedSite i ↦ j.val)).det
  have he : (fun w ↦ p.eval w) = fun w ↦ (principalMinor (shiftedBandMatrix A w) i).det := by
    funext w
    change (Polynomial.evalRingHom w)
      ((shiftedPolynomialMatrix A).submatrix
        (fun j : DeletedSite i ↦ j.val) (fun j : DeletedSite i ↦ j.val)).det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det (congrArg (fun M : BandMatrix W ℓ ↦ principalMinor M i)
      (eval_shiftedPolynomialMatrix A w))
  rw [← he]
  exact AnalyticOnNhd.eval_polynomial p z (mem_univ _)

/-- The retained equations determine an analytic pinned candidate away
from the roots of the principal minor. -/
theorem analyticAt_pinnedRowCandidate_coord (A : BandMatrix W ℓ) (i j : Site W ℓ) (z : ℂ)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    AnalyticAt ℂ (fun w ↦ pinnedRowCandidate A w i j) z := by
  let e : Unit ↪ Site W ℓ := ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hDen := analyticAt_shiftedPrincipalMinor_det A i z
  have hNum := analyticOnNhd_rowDetCoefficient A i e () z (mem_univ _)
  have he : (fun w ↦ pinnedRowCandidate A w i j) =ᶠ[𝓝 z]
      fun w ↦ rowDetCoefficient A i e w ()/(principalMinor (shiftedBandMatrix A w) i).det := by
    filter_upwards [hDen.continuousAt.eventually_ne hz] with w hw
    rw [rowDetCoefficient_eq_pinCandidate_mul_minor A i e w hw,
      mul_div_cancel_right₀ _ hw]
    rfl
  exact (hNum.div hDen hz).congr he.symm

noncomputable def pinnedPencilCoefficients (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (z : ℂ) : J → ℂ := fun j ↦ pinnedRowCandidate A z i (e j)

noncomputable def pinnedPencilCoefficientDerivatives (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (z : ℂ) : J → ℂ := fun j ↦ deriv (fun w ↦ pinnedRowCandidate A w i (e j)) z

theorem hasDerivAt_pinnedPencilAction (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x : J → ℂ) (z : ℂ)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    HasDerivAt (fun w ↦ gaussianRowAction (pinnedPencilCoefficients A i e w) x)
      (gaussianRowAction (pinnedPencilCoefficientDerivatives A i e z) x) z := by
  unfold gaussianRowAction pinnedPencilCoefficients pinnedPencilCoefficientDerivatives
  exact HasDerivAt.fun_sum (fun j _ ↦
    (analyticAt_pinnedRowCandidate_coord A i (e j) z hz).differentiableAt.hasDerivAt.mul_const (x j))

theorem rowResolventQuotient_eq_pinnedPencilAction_div (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x y : J → ℂ) (z : ℂ) (hA : ∀ j, A i j=0)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    rowResolventQuotient (addGaussianRow A i e x) i (embeddedGaussianRow e y) z =
      gaussianRowAction (pinnedPencilCoefficients A i e z) y /
        (gaussianRowAction (pinnedPencilCoefficients A i e z) x-z) := by
  let X := addGaussianRow A i e x
  let D := (principalMinor (shiftedBandMatrix A z) i).det
  let a := pinnedPencilCoefficients A i e z
  have hX : (principalMinor (shiftedBandMatrix X z) i).det = D :=
    congrArg Matrix.det (shiftedPrincipalMinor_addGaussianRow A z i e x)
  have hB : (principalMinor (shiftedBandMatrix X z) i).det ≠ 0 := by rw [hX]; exact hz
  have hAz : pinnedRowResidual A z i = -z := by
    rw [pinnedRowResidual_eq_action_sub]
    simp [Matrix.mulVec,dotProduct,hA]
  have hG : (rowReplacementDetPolynomial X i (embeddedGaussianRow e y)).eval z =
      gaussianRowAction a y * D := by
    unfold X
    rw [rowReplacementDetPolynomial_addGaussianRow, eval_rowReplacementDetPolynomial_embeddedGaussianRow]
    change (∑ j, rowDetCoefficient A i e z j*y j)=(∑ j, a j*y j)*D
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [rowDetCoefficient_eq_pinCandidate_mul_minor A i e z hz]
    change a j*D*y j=a j*y j*D
    ring
  have hF : (shiftedDetPolynomial X).eval z = (gaussianRowAction a x-z)*D := by
    rw [eval_shiftedDetPolynomial,det_shiftedBandMatrix_eq_residual_mul_minor X z i hB,hX]
    unfold X
    rw [pinnedRowResidual_addGaussianRow,hAz]
    rfl
  change rowResolventQuotient X i (embeddedGaussianRow e y) z = _
  rw [rowResolventQuotient,hG,hF,mul_div_mul_right _ _ hz]

/-- The derivative numerator coefficients in the scalar row chart. -/
noncomputable def pinnedPencilDerivativeCoefficients (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x : J → ℂ) (z : ℂ) : J → ℂ :=
  let a := pinnedPencilCoefficients A i e z
  let aD := pinnedPencilCoefficientDerivatives A i e z
  fun j ↦ (gaussianRowAction a x-z) * aD j - (gaussianRowAction aD x-1) * a j

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_rowResolventQuotient_pinnedPencilAction (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x y : J → ℂ) (z : ℂ) (hA : ∀ j, A i j=0)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    (hf : gaussianRowAction (pinnedPencilCoefficients A i e z) x-z ≠ 0) :
    HasDerivAt (rowResolventQuotient (addGaussianRow A i e x) i (embeddedGaussianRow e y))
      (gaussianRowAction (pinnedPencilDerivativeCoefficients A i e x z) y /
        (gaussianRowAction (pinnedPencilCoefficients A i e z) x-z)^2) z := by
  let a := pinnedPencilCoefficients A i e z
  let aD := pinnedPencilCoefficientDerivatives A i e z
  let f := gaussianRowAction a x-z
  let fD := gaussianRowAction aD x-1
  have hG := hasDerivAt_pinnedPencilAction A i e y z hz
  have hF := (hasDerivAt_pinnedPencilAction A i e x z hz).sub (hasDerivAt_id z)
  have hd := hG.fun_div hF hf
  have he : gaussianRowAction (pinnedPencilDerivativeCoefficients A i e x z) y =
      gaussianRowAction aD y*f - gaussianRowAction a y*fD := by
    change (∑ j, (f*aD j-fD*a j)*y j) = (∑ j, aD j*y j)*f-(∑ j, a j*y j)*fD
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hEq : rowResolventQuotient (addGaussianRow A i e x) i (embeddedGaussianRow e y) =ᶠ[𝓝 z]
      fun w ↦ gaussianRowAction (pinnedPencilCoefficients A i e w) y /
        (gaussianRowAction (pinnedPencilCoefficients A i e w) x-w) := by
    filter_upwards [(analyticAt_shiftedPrincipalMinor_det A i z).continuousAt.eventually_ne hz]
      with w hw
    exact rowResolventQuotient_eq_pinnedPencilAction_div A i e x y w hA hw
  rw [he]
  exact hd.congr_of_eventuallyEq hEq

theorem pinnedPencilDerivativeCoefficients_at_pin (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (x : J → ℂ) (z : ℂ) (j : J) (hj : e j=i) :
    pinnedPencilDerivativeCoefficients A i e x z j =
      -(gaussianRowAction (pinnedPencilCoefficientDerivatives A i e z) x-1) := by
  have hP : pinnedPencilCoefficients A i e z j = 1 := by
    simp [pinnedPencilCoefficients,hj]
  have hD : pinnedPencilCoefficientDerivatives A i e z j = 0 := by
    unfold pinnedPencilCoefficientDerivatives
    simp [hj,pinnedRowCandidate_at_pin,deriv_const]
  simp [pinnedPencilDerivativeCoefficients,hP,hD]

end NHBandPoisson
