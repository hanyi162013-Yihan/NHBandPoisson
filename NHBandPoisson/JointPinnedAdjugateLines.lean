module

public import NHBandPoisson.AdjugatePinnedMass
public import NHBandPoisson.BoxResolventMoments

public import NHBandPoisson.JointSquareChart

/-! Recover both coordinate-pinned eigenlines from the adjugate on the
spectral locus with all principal cofactors nonzero. -/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def jointPinnedAdjugateLine (Y : Matrix I I ℂ) (i : I) : I → ℂ :=
  fun j ↦ Y.adjugate j i/Y.adjugate i i

theorem measurable_jointPinnedAdjugateLine (i : I) :
    Measurable (fun Y : Matrix I I ℂ ↦ jointPinnedAdjugateLine Y i) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  exact (continuous_adjugate_apply j i).measurable.div (continuous_adjugate_apply i i).measurable

theorem jointPinnedAdjugateLine_at_pin (Y : Matrix I I ℂ) (i : I) (hi : Y.adjugate i i≠0) :
    jointPinnedAdjugateLine Y i i=1 := div_self hi

theorem mulVec_jointPinnedAdjugateLine (Y : Matrix I I ℂ) (i : I) (hY : Y.det=0) :
    Y *ᵥ jointPinnedAdjugateLine Y i=0 := by
  have h : jointPinnedAdjugateLine Y i=(Y.adjugate i i)⁻¹ • (Y.adjugate *ᵥ Pi.single i 1) := by
    rw [Matrix.mulVec_single]
    funext j
    simp [jointPinnedAdjugateLine,div_eq_mul_inv,mul_comm]
  rw [h,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,hY,zero_smul,Matrix.zero_mulVec,smul_zero]

theorem eq_jointPinnedAdjugateLine_of_kernel (Y : Matrix I I ℂ) (i : I) (v : I → ℂ)
    (hi : Y.adjugate i i≠0) (hv : v i=1) (hY : Y *ᵥ v=0) :
    v=jointPinnedAdjugateLine Y i := by
  funext j
  change v j=Y.adjugate j i/Y.adjugate i i
  exact (eq_div_iff hi).mpr (adjugate_apply_eq_pinned_outer Y v i hY hv j i).symm

theorem jointPinnedAdjugateLine_ne_zero (Y : Matrix I I ℂ) (i : I) (hY : Y.det=0)
    (hD : ∀ j, Y.adjugate j j≠0) (j : I) : jointPinnedAdjugateLine Y i j≠0 := by
  have h := adjugate_apply_eq_pinned_outer Y (jointPinnedAdjugateLine Y i) i
    (mulVec_jointPinnedAdjugateLine Y i hY) (jointPinnedAdjugateLine_at_pin Y i (hD i)) j j
  intro hz
  rw [hz,zero_mul] at h
  exact hD j h

theorem jointPinnedAdjugateLine_transpose_vecMul (Y : Matrix I I ℂ) (i : I) (hY : Y.det=0) :
    jointPinnedAdjugateLine Yᵀ i ᵥ*Y=0 := by
  rw [← Matrix.mulVec_transpose]
  exact mulVec_jointPinnedAdjugateLine Yᵀ i (by rw [Matrix.det_transpose,hY])

theorem eq_jointPinnedAdjugateLine_transpose_of_kernel (Y : Matrix I I ℂ) (i : I) (v : I → ℂ)
    (hi : Y.adjugate i i≠0) (hv : v i=1) (hY : v ᵥ*Y=0) :
    v=jointPinnedAdjugateLine Yᵀ i := by
  rw [← Matrix.mulVec_transpose] at hY
  apply eq_jointPinnedAdjugateLine_of_kernel Yᵀ i v _ hv hY
  simpa only [← Matrix.adjugate_transpose,Matrix.transpose_apply] using hi

theorem jointChartLine_restrict_eq {n : ℕ} (v : Fin (n+1) → ℂ) (hv : v (Fin.last n)=1) :
    jointChartLine (v ∘ Fin.castSucc)=v := by
  funext j
  refine Fin.lastCases ?_ (fun e ↦ ?_) j
  · simpa only [jointChartLine,Fin.snoc_last] using hv.symm
  · simp [jointChartLine]

end NHBandPoisson
