module

public import NHBandPoisson.GinibreRingAmplitudeComplement
public import NHBandPoisson.GinibrePhysicalFrameVolterra
public import NHBandPoisson.GinibreSchurFrameGaugeCost

/-! The Schur cost in the physical amplitude frame equals the cost of
the mean-normalized mass field. Common scalar normalization cancels
from every conditional quadratic form. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "I" => J×F
local notation "n" => finRotate (l+1)

private theorem ginibre_re_sum_sites (f : J → ℂ) :
    (∑ i, f i).re=∑ i, (f i).re :=
  map_sum Complex.reCLM f Finset.univ

theorem ginibreFlagMeanCost_eq_schurFrameCost_of_heights
    (hL : 3≤l+1) (H : J → M) (hH : ∀ i, IsUnit (H i).det) {c : ℂ} (hc : c≠0) (T : M) :
    let V := c • ginibreRingAmplitudeFrameFromHeights H
    let F₀ := ginibreFrameSiteMass H
    let S₀ := ginibreFrameSmoothedMass n H
    ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V T=
      ginibreSchurFrameCost F₀ S₀ T := by
  intro V F₀ S₀
  let V₀ := ginibreRingAmplitudeFrameFromHeights H
  let d := Units.mk0 (c*star c) (mul_ne_zero hc (star_ne_zero.mpr hc))
  have hBlock (i : J) : Vᴴ*ginibreRingAmplitudeBlock i*V=(d:ℂ) • F₀ i := by
    rw [ginibreRingAmplitudeBlock_crossGram]
    change (c • (H i)ᴴ)ᴴ*(c • (H i)ᴴ)=(d:ℂ) • (H i*(H i)ᴴ)
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rfl
  have hCov (i : J) : flagConstraintCovariance (ginibreRingAmplitudeActive i) V=d • S₀ i := by
    have h := ginibreRingAmplitudeFrame_constraintGram hL H i
    change V₀ᴴ*ginibreRingAmplitudeActive i*V₀=S₀ i at h
    change (c • V₀)ᴴ*ginibreRingAmplitudeActive i*(c • V₀)=d • S₀ i
    simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Units.smul_def,h]
    rfl
  have hTerm (i : J) :
      Tᴴ*(Vᴴ*ginibreRingAmplitudeBlock i*V)*T*(flagConstraintCovariance (ginibreRingAmplitudeActive i) V)⁻¹=
        Tᴴ*F₀ i*T*(S₀ i)⁻¹ := by
    rw [hBlock,hCov,Matrix.inv_smul' _ d (isUnit_det_ginibreFrameSmoothedMass H hH i)]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Units.smul_def,smul_smul]
    have hd : (↑d⁻¹:ℂ)*(↑d:ℂ)=1 := congrArg Units.val (inv_mul_cancel d)
    rw [hd,one_smul]
  simp only [ginibreFlagMeanCost,ginibreSchurFrameCost,ginibreSchurFramePairing,hTerm,ginibre_re_sum_sites]

theorem ginibreSchurFrameCost_nonneg_of_heights
    (H : J → M) (hH : ∀ i, IsUnit (H i).det) (T : M) :
    0≤ginibreSchurFrameCost (ginibreFrameSiteMass H) (ginibreFrameSmoothedMass n H) T := by
  unfold ginibreSchurFrameCost ginibreSchurFramePairing
  rw [ginibre_re_sum_sites]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let A := Tᴴ*H i
  let S := ginibreFrameSmoothedMass n H i
  have hP := (ginibreFrameSmoothedMass_posDef H hH i).inv.posSemidef.conjTranspose_mul_mul_same A
  have hTrace : (Tᴴ*ginibreFrameSiteMass H i*T*S⁻¹).trace=(Aᴴ*S⁻¹*A).trace := by
    rw [show Tᴴ*ginibreFrameSiteMass H i*T=A*Aᴴ by
      simp only [ginibreFrameSiteMass,A,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc],
      Matrix.mul_assoc,Matrix.trace_mul_comm]
  rw [hTrace]
  exact (Complex.nonneg_iff.mp hP.trace_nonneg).1

end NHBandPoisson
