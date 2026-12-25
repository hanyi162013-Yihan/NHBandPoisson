module

public import NHBandPoisson.GinibreMatrixExponentialTaylor
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The inverse function theorem gives a smooth matrix logarithm near the identity. -/

@[expose] public noncomputable section

open Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "operatorTopology" =>
  Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem ginibreMatrixExponential_strictDeriv :
    HasStrictFDerivAt (ginibreMatrixExponential (k:=k))
      (ContinuousLinearEquiv.refl ℂ M : M →L[ℂ] M) 0 :=
  hasStrictFDerivAt_exp_zero

def ginibreMatrixLogNear (X : M) : M :=
  ginibreMatrixExponential_strictDeriv.localInverse ginibreMatrixExponential
    (ContinuousLinearEquiv.refl ℂ M) 0 X

@[simp] theorem ginibreMatrixLogNear_one : ginibreMatrixLogNear (1:M)=0 := by
  have h := ginibreMatrixExponential_strictDeriv (k:=k) |>.localInverse_apply_image
  simpa only [ginibreMatrixLogNear,ginibreMatrixExponential,exp_zero] using h

theorem eventually_ginibreMatrixLogNear_exp :
    ∀ᶠ X : M in 𝓝 0, ginibreMatrixLogNear (ginibreMatrixExponential X)=X :=
  (ginibreMatrixExponential_strictDeriv (k:=k)).eventually_left_inverse

theorem eventually_ginibreMatrixExponential_logNear :
    letI : TopologicalSpace M := operatorTopology
    ∀ᶠ X : M in 𝓝 (1:M), ginibreMatrixExponential (ginibreMatrixLogNear X)=X := by
  have h := ginibreMatrixExponential_strictDeriv (k:=k) |>.eventually_right_inverse
  have hZero : ginibreMatrixExponential (0:M) = 1 := exp_zero
  rw [hZero] at h
  exact h

theorem ginibreMatrixLogNear_hasStrictFDerivAt :
    letI : TopologicalSpace M := operatorTopology
    HasStrictFDerivAt (ginibreMatrixLogNear (k:=k)) (1 : M →L[ℂ] M) (1:M) := by
  have h := ginibreMatrixExponential_strictDeriv (k:=k) |>.to_localInverse
  have hZero : ginibreMatrixExponential (0:M) = 1 := exp_zero
  rw [hZero] at h
  exact h

theorem ginibreMatrixLogNear_contDiffAt :
    ContDiffAt ℂ ⊤ (ginibreMatrixLogNear (k:=k)) (1:M) := by
  have hAnalytic : AnalyticAt ℂ (ginibreMatrixExponential (k:=k)) (0:M) :=
    NormedSpace.exp_analytic _
  have hSmooth : ContDiffAt ℂ ⊤ (ginibreMatrixExponential (k:=k)) (0:M) :=
    hAnalytic.contDiffAt
  have h := hSmooth.to_localInverse ginibreMatrixExponential_strictDeriv.hasFDerivAt
    (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
  have hZero : ginibreMatrixExponential (0:M) = 1 := exp_zero
  rw [hZero] at h
  exact h

theorem ginibreMatrixExponential_add_of_commute {X Y : M} (h : Commute X Y) :
    ginibreMatrixExponential (X+Y) = ginibreMatrixExponential X*ginibreMatrixExponential Y :=
  NormedSpace.exp_add_of_commute h

theorem ginibreMatrixExponential_nonsing_inv (X : M) :
    (ginibreMatrixExponential X)⁻¹ = ginibreMatrixExponential (-X) := by
  apply Matrix.inv_eq_right_inv
  rw [← ginibreMatrixExponential_add_of_commute (Commute.refl X).neg_right,add_neg_cancel]
  exact exp_zero

end NHBandPoisson
