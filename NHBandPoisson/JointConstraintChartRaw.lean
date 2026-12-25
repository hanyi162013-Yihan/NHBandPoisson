module

public import NHBandPoisson.JointConstraintPathChart

/-! An explicit formula for the joint chart, using a single fixed
incidence inverse. It separates all divisions by the two line coordinates. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {K : Type*} [Field K] {n : ℕ}

def jointPathResidualWeights (l r : Fin (n+1) → K) (p : JointPathPivotCoordinates K n) :
    JointPathPivotCoordinates K n :=
  (fun i ↦ l i*p.1 i,fun e ↦ r e.castSucc*p.2 e)

def jointPathEntryUnscale (l r : Fin (n+1) → K) (p : JointPathPivotCoordinates K n) :
    JointPathPivotCoordinates K n :=
  (fun i ↦ (l i*r i)⁻¹*p.1 i,fun e ↦ (l e.castSucc*r e.succ)⁻¹*p.2 e)

noncomputable def jointPathConstraintChartRaw (l r : Fin (n+1) → K) (H : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    Matrix (Fin (n+1)) (Fin (n+1)) K :=
  H+jointPathPivotMatrix
    (jointPathEntryUnscale l r (jointPathPivotIncidenceEquiv.symm
      (jointPathResidualWeights l r (-(jointPathReducedAction l r H)))))

theorem jointPathResidualScale_symm_apply (l r : Fin (n+1) → K) (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0)
    (p : JointPathPivotCoordinates K n) :
    (jointPathResidualScale l r hl hr).symm p=jointPathResidualWeights l r p := by
  apply (jointPathResidualScale l r hl hr).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    change p.1 i=(l i)⁻¹*(l i*p.1 i)
    rw [← mul_assoc,inv_mul_cancel₀ (hl i),one_mul]
  · funext e
    change p.2 e=(r e.castSucc)⁻¹*(r e.castSucc*p.2 e)
    rw [← mul_assoc,inv_mul_cancel₀ (hr e.castSucc),one_mul]

theorem jointPathEntryScale_symm_apply (l r : Fin (n+1) → K) (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0)
    (p : JointPathPivotCoordinates K n) :
    (jointPathEntryScale l r hl hr).symm p=jointPathEntryUnscale l r p := rfl

theorem jointPathConstraintChartRaw_eq (l r : Fin (n+1) → K) (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0)
    (H : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    jointPathConstraintChartRaw l r H=jointPathConstraintChart l r hl hr H := by
  unfold jointPathConstraintChartRaw jointPathConstraintChart jointPathPivotAction
  simp only [LinearEquiv.symm_trans_apply,jointPathResidualScale_symm_apply,jointPathEntryScale_symm_apply]

end NHBandPoisson
