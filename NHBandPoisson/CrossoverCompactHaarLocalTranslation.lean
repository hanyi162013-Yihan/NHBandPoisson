module

public import NHBandPoisson.GinibreExponentialHaarDensity

/-! The Haar volume of a scaled exponential coordinate followed by a
left translation gains only the scaling determinant and the Haar density
at the scaled coordinate. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "U" => ComplexUnitary (Fin k)
local notation "V" => (I→ℝ)

theorem ginibreExponentialChartDensity_mul_abs_det_scaled_leftTranslation
    (u : U) (b : ℝ) (F : V→V) (x : V)
    (hF : DifferentiableAt ℝ F x)
    (hIn : DifferentiableAt ℝ (@ginibreExponentialCayley k) (b • x))
    (hOut : DifferentiableAt ℝ (@ginibreExponentialCayley k) (F x))
    (hDomain : ginibreExponentialCayley (b • x)∈ginibreCayleyTranslationDomain u)
    (hLaw : (ginibreExponentialCayley ∘ F) =ᶠ[𝓝 x]
      (fun y ↦ ginibreCayleyCoordinateTranslation u (ginibreExponentialCayley (b • y)))) :
    ginibreExponentialChartDensity (F x)*|(fderiv ℝ F x).det|=
      |b|^(k*k)*ginibreExponentialChartDensity (b • x) := by
  let θ := @ginibreExponentialCayley k
  let L := ginibreCayleyCoordinateTranslation u
  let S : V→L[ℝ] V := b • 1
  let D₀ := fderiv ℝ θ (b • x)
  let D₁ := fderiv ℝ θ (F x)
  let D := fderiv ℝ F x
  let J := fderiv ℝ L (θ (b • x))
  let ρ (y : V) := ginibreCayleyDensity (ginibreHermitianCoordinateMap k y)
  have hL : DifferentiableAt ℝ L (θ (b • x)) := ginibreCayleyCoordinateTranslation_differentiableAt u _ hDomain
  have hDX : HasFDerivAt (fun y : V ↦ θ (b • y)) (D₀.comp S) x :=
    hIn.hasFDerivAt.comp x S.hasFDerivAt
  have hLeft : HasFDerivAt (θ ∘ F) (D₁.comp D) x := hOut.hasFDerivAt.comp x hF.hasFDerivAt
  have hRight : HasFDerivAt (L ∘ fun y : V ↦ θ (b • y)) (J.comp (D₀.comp S)) x :=
    (show HasFDerivAt L J ((fun y : V ↦ θ (b • y)) x) from hL.hasFDerivAt).comp x hDX
  have hDeriv : D₁.comp D=J.comp (D₀.comp S) :=
    (hLeft.congr_of_eventuallyEq hLaw.symm).unique hRight
  have hDet : D₁.det*D.det=J.det*(D₀.det*S.det) := by
    have h := congrArg (fun A : V→L[ℝ] V ↦ A.det) hDeriv
    change (D₁.toLinearMap.comp D.toLinearMap).det=
      (J.toLinearMap.comp (D₀.toLinearMap.comp S.toLinearMap)).det at h
    simpa only [LinearMap.det_comp] using h
  have hScale : |S.det|=|b|^(k*k) := by
    change |(b • (LinearMap.id : V→ₗ[ℝ] V)).det|=_
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,abs_pow]
  let y := θ (b • x)
  have hTranslate : ρ (L y)*|J.det|=ρ y := by
    have hT := ginibreCayleyCoordinateDensity_translation u y hDomain
    change ENNReal.ofReal |J.det| * ENNReal.ofReal (ρ (L y))=ENNReal.ofReal (ρ y) at hT
    have hz : 0≤ρ y := by dsimp only [ρ,ginibreCayleyDensity]; positivity
    have hLz : 0≤ρ (L y) := by dsimp only [ρ,ginibreCayleyDensity]; positivity
    rw [mul_comm,← ENNReal.ofReal_mul hLz] at hT
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hLz (abs_nonneg _)),ENNReal.toReal_ofReal hz] using
      congrArg ENNReal.toReal hT
  have hPoint : θ (F x)=L y := hLaw.eq_of_nhds
  have hAbs : |D₁.det| * |D.det| = |J.det| * (|D₀.det| * |b|^(k*k)) := by
    simpa only [abs_mul,hScale] using congrArg abs hDet
  change (ρ (θ (F x))*|D₁.det|) * |D.det|=|b|^(k*k)*(ρ y*|D₀.det|)
  rw [hPoint,mul_assoc,hAbs,← mul_assoc,hTranslate]
  ring

end NHBandPoisson
