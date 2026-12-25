module

public import NHBandPoisson.GinibreFrameDiagonalJacobianLog
public import NHBandPoisson.GinibreFrameTangentCovariance
public import NHBandPoisson.GinibreTangentFrobeniusVolume
public import NHBandPoisson.GinibreGaussianOddCancellation

/-! The linear Jacobian correction is centered under the full tangent Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {k n : ℕ}
local notation "K" => GinibreHermitianComponent k
local notation "I" => Fin (n+1)
local notation "U" => (K → RingIncrements (n+1))
local notation "V" => EuclideanSpace ℝ (I × K)

private theorem ginibreHermitianTangentOfComponents_neg (z : K → ℝ) :
    ginibreHermitianTangentOfComponents (-z)= -ginibreHermitianTangentOfComponents z := by
  apply Prod.ext
  · rfl
  · funext p
    apply Complex.ext <;>
      simp only [ginibreHermitianTangentOfComponents,Pi.neg_apply,Prod.snd_neg,Complex.neg_re,
        Complex.neg_im,neg_div]

theorem integral_ginibreFrameJacobianFirstVariation_tangent_eq_zero {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    ∫ x : U, ginibreFrameJacobianFirstVariation k n (ginibreFrameTangentFreeCoordinates x)
      ∂ginibrePositiveFrameTangentGaussian k n q W = 0 := by
  let μ := ginibrePositiveFrameTangentGaussian k n q W
  let P := ginibreFrameTangentCoordinates (k:=k) (n:=n)
  let R (z : V) (i : Fin n) := ginibreHermitianTangentOfComponents (fun p : K ↦ z (i.castSucc,p))
  let L := ginibreFrameJacobianFirstVariation k n
  let F (z : V) := L (R z)
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_ginibreHermitianTangentOfComponents.comp
    exact measurable_pi_iff.mpr fun p ↦ (EuclideanSpace.proj (𝕜:=ℝ) (i.castSucc,p)).continuous.measurable
  have hF : Measurable F := L.toContinuousLinearMap.continuous.measurable.comp hR
  have hNeg (z : V) : F (-z)= -F z := by
    have h : R (-z)= -R z := by
      funext i
      exact ginibreHermitianTangentOfComponents_neg _
    change L (R (-z))= -L (R z)
    rw [h,map_neg]
  obtain ⟨C,hC,hCov⟩ := exists_ginibreFrameTangentCoordinates_covariance_bound hδ hδ'
  obtain ⟨S,hS,_,hLaw⟩ := hCov k n hq hBulk hW
  change (∫ x, F (P x) ∂μ)=0
  rw [← integral_map measurable_ginibreFrameTangentCoordinates.aemeasurable hF.aestronglyMeasurable,hLaw]
  exact integral_odd_multivariateGaussian_zero_eq_zero hS hF hNeg

end NHBandPoisson
