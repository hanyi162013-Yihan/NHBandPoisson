module

public import NHBandPoisson.GinibreCayleyTranslationDifference
public import NHBandPoisson.GinibreMatrixLogChart
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Ring.Units

/-! The derivative of a Cayley chart translation is a Hermitian congruence. -/

@[expose] public noncomputable section

open Matrix Filter ContinuousLinearMap
open scoped Matrix.Norms.Operator Topology RightActions

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "operatorTopology" =>
  Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem hasFDerivAt_ginibreCayleyTranslationQ (V : U) (H : M) :
    HasFDerivAt (ginibreCayleyTranslationQ V)
      (Complex.I • (ContinuousLinearMap.mul ℂ M (V.val-1))) H := by
  have h := (((ContinuousLinearMap.mul ℂ M (V.val-1)).hasFDerivAt (x:=H)).const_smul Complex.I).const_add
    (V.val+1)
  convert h using 1
  funext K
  exact ginibreCayleyTranslationQ_affine V K

def ginibreCayleyTranslationDerivative (V : U) (H : M) :
    letI : TopologicalSpace M := operatorTopology
    M →L[ℂ] M :=
  let Q := ginibreCayleyTranslationQ V H
  (4:ℂ) • ContinuousLinearMap.mulLeftRight ℂ M (Q⁻¹)ᴴ Q⁻¹

theorem ginibreCayleyTranslationDerivative_apply (V : U) (H K : M) :
    ginibreCayleyTranslationDerivative V H K =
      (4:ℂ) • (((ginibreCayleyTranslationQ V H)⁻¹)ᴴ*K*(ginibreCayleyTranslationQ V H)⁻¹) :=
  rfl

theorem hasFDerivAt_ginibreCayleyTranslation (V : U) (H : M) (hH : H.IsHermitian)
    (hQ : IsUnit (ginibreCayleyTranslationQ V H).det) :
    HasFDerivAt (ginibreCayleyTranslation V) (ginibreCayleyTranslationDerivative V H) H := by
  let : TopologicalSpace M := operatorTopology
  let Q := ginibreCayleyTranslationQ V
  let P := (Q H)⁻¹
  let J := (4:ℂ) • ContinuousLinearMap.mul ℂ M Pᴴ
  let L (K : M) := J (K-H)
  have hQd := hasFDerivAt_ginibreCayleyTranslationQ V H
  have hUnit : IsUnit (Q H) := (Matrix.isUnit_iff_isUnit_det _).mpr hQ
  have hInv : DifferentiableAt ℂ (fun K : M ↦ (Q K)⁻¹) H := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse,Q] using hQd.differentiableAt.inverse hUnit
  have hNear : ∀ᶠ K in 𝓝 H, IsUnit (Q K).det := by
    have hU : {Y : M | IsUnit Y} ∈ 𝓝 (Q H) := Units.isOpen.mem_nhds hUnit
    have h := hQd.continuousAt
    change Tendsto Q (𝓝 H) (𝓝 (Q H)) at h
    exact (h.eventually hU).mono fun _ hK ↦ (Matrix.isUnit_iff_isUnit_det _).mp hK
  have hL : HasFDerivAt L J H := by
    have h := J.hasFDerivAt.comp H ((hasFDerivAt_id H).sub_const H)
    exact h
  have hL₀ : L H=0 := by unfold L; rw [sub_self,map_zero]
  have hProd := (hL.fun_mul' hInv.hasFDerivAt).const_add (ginibreCayleyTranslation V H)
  rw [hL₀,zero_smul,zero_add] at hProd
  have hEq : ginibreCayleyTranslation V =ᶠ[𝓝 H]
      (fun K ↦ ginibreCayleyTranslation V H+L K*(Q K)⁻¹) := by
    filter_upwards [hNear] with K hK
    have h := ginibreCayleyTranslation_difference V H K hH hQ hK
    calc
      _ = ginibreCayleyTranslation V H+(ginibreCayleyTranslation V K-ginibreCayleyTranslation V H) := by abel
      _ = _ := by
        rw [h]
        change _ = ginibreCayleyTranslation V H+((4:ℂ) • (Pᴴ*(K-H)))*(Q K)⁻¹
        rw [Matrix.smul_mul]
  have hDeriv : J <• P = ginibreCayleyTranslationDerivative V H := by
    apply ContinuousLinearMap.ext
    intro K
    change (((4:ℂ) • (Pᴴ*K))*P)=_
    rw [Matrix.smul_mul,ginibreCayleyTranslationDerivative_apply]
  exact hDeriv ▸ hProd.congr_of_eventuallyEq hEq

end NHBandPoisson
