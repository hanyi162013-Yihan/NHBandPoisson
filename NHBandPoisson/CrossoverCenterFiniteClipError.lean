module

public import NHBandPoisson.CrossoverCenterFiniteMarkedTest
public import NHBandPoisson.CrossoverCenterFiniteSourceClip

/-! Pointwise error of removing the finite clips on the bounded
height and energy region. -/

@[expose] public noncomputable section

open Matrix
open scoped ENNReal BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "R[" k "," l "]" => (J[l]→M[k])
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))

set_option maxHeartbeats 3500000 in
theorem norm_crossoverCenterFiniteMarkedTest_sub_uncut_le
    {k l : ℕ} {Ω : Type*} (W : ℕ) (d : F[k]→ℂ) (Z : Ω→V[k,l])
    (z : (G[k]×I[k])×((Ω×R[k,l])×X[k,l])) {r₁ r₂ r₃ ε : ℝ}
    (h₁ : 0<r₁) (h₂ : 0<r₂) (h₃ : 0<r₃) (hε : 0≤ε) :
    let T := schurFlagUpperOfSpectral d z.1.2
    let Y := ginibreClosedHeightReadout z.1.1 (crossoverCompactDecodedChartIncrements (Z z.2.1.1))
    let s := crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1)) z.2.1.2 Y *
      (Real.exp (-crossoverSourcePositiveFiniteCost W T z.2.2):ℂ)
    let b := crossoverCenterPhysicalBorderDeterminant z.2.2 Y z.2.1.2 W (diagonal d) T
    let e := crossoverCenterPhysicalEdgeRatioPhaseRemoved
      (ginibreFrameClosedTangentField z.2.2) (crossoverCenterPhysicalAngularLog z.1.1 (Z z.2.1.1))
    let m := (crossoverCenterWishartFieldDetPower (k+1) z.2.1.2).toReal
    ‖s‖≤r₁+ε → ‖b‖≤r₂ → ‖e‖≤r₃ →
    ‖m • crossoverCenterFiniteMarkedTest W d Z (fun _ ↦ (1:P[k]→ᵇℂ))
        (crossoverComplexClip r₁ h₁) (crossoverComplexClip r₂ h₂) (crossoverComplexClip r₃ h₃) z -
      crossoverCenterUncutMarkedIntegrand W d z.1.1 z.1.2 (Z z.2.1.1) z.2.1.2 z.2.2‖≤
    m*(ε*r₂*r₃) := by
  intro T Y s b e m hs hb he
  let p := crossoverCenterOrdinaryChartPhase W (Z z.2.1.1)
  change ‖m • (1*(p*(crossoverComplexClip r₁ h₁ s*crossoverComplexClip r₂ h₂ b)*
    crossoverComplexClip r₃ h₃ e))-m • (p*(s*b)*e)‖≤_
  rw [one_mul,crossoverComplexClip_eq_self_of_norm_le h₂ hb,crossoverComplexClip_eq_self_of_norm_le h₃ he,
    ← smul_sub,show p*(crossoverComplexClip r₁ h₁ s*b)*e-p*(s*b)*e=
      p*((crossoverComplexClip r₁ h₁ s-s)*b)*e by ring,
    norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simp only [norm_mul]
  have hp : ‖p‖≤1 := norm_crossoverCenterOrdinaryChartPhase_le W _
  have hs' : ‖crossoverComplexClip r₁ h₁ s-s‖≤ε := by
    rw [norm_crossoverComplexClip_sub_self]
    exact max_le hε (by linarith)
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hp) (norm_nonneg _)).trans ?_
  exact mul_le_mul (mul_le_mul hs' hb (norm_nonneg _) hε) he (norm_nonneg _) (by positivity)

end NHBandPoisson
