module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

/-! Subtracting the straight line to the final value is a continuous
operation on paths with the uniform topology. -/

@[expose] public noncomputable section

open scoped Topology

namespace NHBandPoisson

def unitIntervalTime : C(unitInterval, ℝ) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def unitIntervalBridge (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  f-f 1 • unitIntervalTime

theorem continuous_unitIntervalBridge : Continuous unitIntervalBridge := by
  let D : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
    ContinuousLinearMap.id ℝ _ -
      (ContinuousMap.evalCLM ℝ (1:unitInterval)).smulRight unitIntervalTime
  exact D.continuous

@[simp] theorem unitIntervalBridge_apply (f : C(unitInterval, ℝ)) (t : unitInterval) :
    unitIntervalBridge f t = f t-(t:ℝ)*f 1 := by
  change f t-f 1*(t:ℝ) = _
  rw [mul_comm (f 1)]

@[simp] theorem unitIntervalBridge_zero (f : C(unitInterval, ℝ)) :
    unitIntervalBridge f 0 = f 0 := by
  rw [unitIntervalBridge_apply]
  simp

@[simp] theorem unitIntervalBridge_one (f : C(unitInterval, ℝ)) :
    unitIntervalBridge f 1 = 0 := by
  rw [unitIntervalBridge_apply]
  simp

def unitIntervalBridgeProfile (g : unitInterval → ℝ) (t : unitInterval) : ℝ :=
  g t-(t:ℝ)*g 1

theorem abs_unitIntervalBridgeProfile_sub_le {f g : unitInterval → ℝ} {ε : ℝ}
    (h : ∀ t : unitInterval, |f t-g t| ≤ ε) (t : unitInterval) :
    |unitIntervalBridgeProfile f t-unitIntervalBridgeProfile g t| ≤ 2*ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 1)
  have he : unitIntervalBridgeProfile f t-unitIntervalBridgeProfile g t =
      (f t-g t)+(-((t:ℝ)*(f 1-g 1))) := by
    unfold unitIntervalBridgeProfile
    ring
  rw [he]
  calc
    _ ≤ |f t-g t|+|-((t:ℝ)*(f 1-g 1))| := abs_add_le _ _
    _ = |f t-g t|+(t:ℝ)*|f 1-g 1| := by rw [abs_neg,abs_mul,abs_of_nonneg t.2.1]
    _ ≤ ε+ε := add_le_add (h t) ((mul_le_mul_of_nonneg_left (h 1) t.2.1).trans
      (mul_le_of_le_one_left hε t.2.2))
    _ = _ := by ring

end NHBandPoisson
