module

public import NHBandPoisson.PoissonSwitchBridgeEnergyTwoNodeQuadrature

/-! The matching moments give exact quadrature for every cubic
polynomial with the omitted sine-variance weights. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson.PlanarPoissonSample

local notation "S" => poissonSwitchBridgeSineVariancePowerTail
local notation "node" => poissonSwitchBridgeEnergyQuadratureNode
local notation "weight" => poissonSwitchBridgeEnergyQuadratureWeight

theorem summable_and_tsum_poissonSwitchBridgeSine_weighted_cubic
    (N : ℕ) (a b c d : ℝ) :
    let f (x : ℝ) := a+b*x+c*x^2+d*x^3
    let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
    Summable (fun k ↦ (x k)^2*f (x k)) ∧
      (∑' k, (x k)^2*f (x k)) = a*S 2 N+b*S 3 N+c*S 4 N+d*S 5 N := by
  intro f x
  have h (q : ℕ) (hq : 0 < q) : Summable (fun k ↦ (x k)^q) :=
    summable_poissonSwitchBridgeSineVariance_pow_tail hq N
  have h₂ := (h 2 (by decide)).mul_left a
  have h₃ := (h 3 (by decide)).mul_left b
  have h₄ := (h 4 (by decide)).mul_left c
  have h₅ := (h 5 (by decide)).mul_left d
  have he (k : ℕ) : (x k)^2*f (x k) = a*(x k)^2+b*(x k)^3+c*(x k)^4+d*(x k)^5 := by
    unfold f
    ring
  refine ⟨(((h₂.add h₃).add h₄).add h₅).congr (fun k ↦ (he k).symm),?_⟩
  simp_rw [he]
  rw [((h₂.add h₃).add h₄).tsum_add h₅,(h₂.add h₃).tsum_add h₄,h₂.tsum_add h₃]
  simp only [tsum_mul_left]
  rfl

theorem poissonSwitchBridgeEnergyQuadrature_exact_cubic (N : ℕ) (a b c d : ℝ) :
    let f (x : ℝ) := a+b*x+c*x^2+d*x^3
    weight N false*f (node N false)+weight N true*f (node N true) =
      a*S 2 N+b*S 3 N+c*S 4 N+d*S 5 N := by
  intro f
  let M := poissonSwitchBridgeEnergyQuadratureMoment N
  calc
    _ = a*M 0+b*M 1+c*M 2+d*M 3 := by unfold f M poissonSwitchBridgeEnergyQuadratureMoment; ring
    _ = _ := by
      unfold M
      rw [poissonSwitchBridgeEnergyQuadrature_moments N 0 (by decide),
        poissonSwitchBridgeEnergyQuadrature_moments N 1 (by decide),
        poissonSwitchBridgeEnergyQuadrature_moments N 2 (by decide),
        poissonSwitchBridgeEnergyQuadrature_moments N 3 (by decide)]

end NHBandPoisson.PlanarPoissonSample
