module

public import NHBandPoisson.DeletedJacobianMoments
public import NHBandPoisson.AlignedInverseOverlapMoment

/-! Convert the compensated determinant inequality into a cofactor
bound for the actual conditioned Gaussian sample. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

theorem determinantMoment_spectralDeletion_scaleColumns {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℂ) (M : I → Matrix I I ℂ) (r c : I) (hc : d c=1) :
    determinantMoment (spectralDeletionMoments (scaleMomentColumns d M) r c)=
      ((‖∏ j, d j‖^2:ℝ):ℂ)*determinantMoment (spectralDeletionMoments M r c) := by
  let e := Equiv.swap r c
  let d' (j : {j : I // j≠r}) := d (e j.val)
  have hM : spectralDeletionMoments (scaleMomentColumns d M) r c=
      scaleMomentColumns d' (spectralDeletionMoments M r c) := by
    funext j
    apply Matrix.ext
    intro k l
    rfl
  have hP : (∏ j, d' j)=∏ j, d j := by
    have h := Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ d (e j)) r
    rw [Equiv.prod_comp e d,show d (e r)=1 by rw [show e r=c from Equiv.swap_apply_left r c,hc],one_mul] at h
    exact h.symm
  rw [hM,determinantMoment_scaleColumns,hP]

variable {W ℓ : ℕ}

theorem aligned_unscaled_inverseOverlap_cofactorMoment_le (b : Fin ℓ) (a : Fin W) (z : ℂ) (hz : ‖z‖≤1)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0<μ k) (hb : μ b=1) :
    let M := jacobianRowSecondMoment (b,a) (alignedPinnedParameter b a z μ)
    (∑ r, (μ r.1/(W:ℝ))*(determinantMoment (spectralDeletionMoments M r (b,a))).re)≤4*(determinantMoment M).re := by
  let J := jacobianRowSecondMoment (b,a) (alignedPinnedParameter b a z μ)
  let M := alignedScaledRowMoments b a z μ
  let s := ∏ k, μ k
  let d := alignedColumnFactors a μ
  have hs : 0<s := Finset.prod_pos (fun k _ ↦ hμ k)
  have hd : d (b,a)=1 := by simp [d,alignedColumnFactors,hb]
  have hS (r : Site W ℓ) :
      determinantMoment (spectralDeletionMoments M r (b,a))=
        (s:ℂ)*determinantMoment (spectralDeletionMoments J r (b,a)) := by
    change determinantMoment (spectralDeletionMoments (scaleMomentColumns d J) r (b,a))=_
    rw [determinantMoment_spectralDeletion_scaleColumns d J r (b,a) hd]
    unfold s d
    rw [norm_prod_alignedColumnFactors_sq a μ (fun k ↦ (hμ k).le)]
  have hD : determinantMoment M=(s:ℂ)*determinantMoment J :=
    determinantMoment_alignedScaledRowMoments b a z μ (fun k ↦ (hμ k).le)
  have h := aligned_inverseOverlap_cofactorMoment_le b a z hz μ hμ hb
  change (∑ r, (μ r.1/(W:ℝ))*(determinantMoment (spectralDeletionMoments M r (b,a))).re)≤4*(determinantMoment M).re at h
  simp_rw [hS,hD,Complex.re_ofReal_mul] at h
  change (∑ r, (μ r.1/(W:ℝ))*(determinantMoment (spectralDeletionMoments J r (b,a))).re)≤
    4*(determinantMoment J).re
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [Finset.mul_sum]
  convert h using 1
  · exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  · ring

theorem aligned_expectedSquaredCofactor_le (b : Fin ℓ) (a : Fin W) (z : ℂ) (hz : ‖z‖≤1)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0<μ k) (hb : μ b=1) :
    let i : Site W ℓ := (b,a)
    let x := alignedPinnedParameter b a z μ
    (∑ r, (μ r.1/(W:ℝ))*(∫ y, ‖(deletedPinnedResidualJacobian i r x y).det‖^2 ∂rowsLaw W ℓ))≤
      4*(expectedPinnedSquaredJacobian i x).toReal := by
  let i : Site W ℓ := (b,a)
  let x := alignedPinnedParameter b a z μ
  have h (r : Site W ℓ) :
      (∫ y, ‖(deletedPinnedResidualJacobian i r x y).det‖^2 ∂rowsLaw W ℓ)=
        (determinantMoment (spectralDeletionMoments (jacobianRowSecondMoment i x) r i)).re := by
    have hh := integral_deletedPinnedResidualJacobian_eq_determinantMoment i r x
    rw [integral_complex_ofReal] at hh
    exact congrArg Complex.re hh
  have h0 : 0≤(determinantMoment (jacobianRowSecondMoment i x)).re := by
    have hh := integral_pinnedResidualJacobian_eq_determinantMoment i x
    rw [integral_complex_ofReal] at hh
    rw [← hh,Complex.ofReal_re]
    exact integral_nonneg (fun _ ↦ sq_nonneg _)
  change (∑ r, (μ r.1/(W:ℝ))*(∫ y, ‖(deletedPinnedResidualJacobian i r x y).det‖^2 ∂rowsLaw W ℓ))≤
    4*(expectedPinnedSquaredJacobian i x).toReal
  simp_rw [h,expectedPinnedSquaredJacobian_eq_determinantMoment,ENNReal.toReal_ofReal h0]
  exact aligned_unscaled_inverseOverlap_cofactorMoment_le b a z hz μ hμ hb

end NHBandPoisson
