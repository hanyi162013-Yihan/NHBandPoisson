module

public import NHBandPoisson.PoissonRawSwitchProfileApproximation
public import NHBandPoisson.PoissonSwitchBrownianBridge

/-! Subtracting the line to the observed final count gives a raw
bridge profile, uniformly close to the interpolated bridge. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonRawSwitchBridgeProfile (n : ℕ) (p : State) (t : unitInterval) : ℝ :=
  unitIntervalBridgeProfile (fun s ↦ poissonCenteredSwitchIncrement 0 (s:ℝ) (n:ℝ) p) t

theorem poissonRawSwitchBridgeProfile_eq (n : ℕ) (p : State) (t : unitInterval) :
    poissonRawSwitchBridgeProfile n p t =
      (poissonLineSwitchCountReal ((t:ℝ)*(n:ℝ)) p-(t:ℝ)*poissonLineSwitchCountReal (n:ℝ) p)/
        Real.sqrt (n:ℝ) := by
  change poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p-
    (t:ℝ)*poissonCenteredSwitchIncrement 0 ((1:unitInterval):ℝ) (n:ℝ) p = _
  rw [poissonCenteredSwitchIncrement_eq t.2.1 (Nat.cast_nonneg _) p,
    poissonCenteredSwitchIncrement_eq (show 0 ≤ ((1:unitInterval):ℝ) from zero_le_one)
      (Nat.cast_nonneg _) p]
  simp only [show ((1:unitInterval):ℝ) = 1 from rfl,one_mul,zero_mul,sub_zero]
  change (poissonLineSwitchCountReal ((t:ℝ)*n) p-(4/Real.pi)*((t:ℝ)*n))/Real.sqrt (n:ℝ)-
    (t:ℝ)*((poissonLineSwitchCountReal (n:ℝ) p-(4/Real.pi)*n)/Real.sqrt (n:ℝ)) = _
  ring

theorem measurable_poissonRawSwitchBridgeProfile_eval (n : ℕ) (t : unitInterval) :
    Measurable (fun p ↦ poissonRawSwitchBridgeProfile n p t) :=
  (measurable_poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ)).sub
    ((measurable_poissonCenteredSwitchIncrement 0 1 (n:ℝ)).const_mul (t:ℝ))

theorem ae_eventually_uniform_poissonRawSwitchBridgeProfile_sub_lt :
    ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ t : unitInterval,
      |poissonRawSwitchBridgeProfile n p t-unitIntervalBridge (poissonInterpolatedCenteredSwitchPath n p) t| < ε := by
  filter_upwards [ae_eventually_uniform_poissonInterpolatedCenteredSwitchPath_sub_lt] with p hp
  intro ε hε
  filter_upwards [hp (ε/4) (by positivity)] with n hn
  intro t
  rw [unitIntervalBridge_apply]
  have h := abs_unitIntervalBridgeProfile_sub_le (f:=fun s ↦ poissonCenteredSwitchIncrement 0 (s:ℝ) (n:ℝ) p)
    (g:=poissonInterpolatedCenteredSwitchPath n p) (ε:=ε/4)
    (fun s ↦ by rw [abs_sub_comm]; exact (hn s).le) t
  exact h.trans_lt (by linarith)

end NHBandPoisson.PlanarPoissonSample
