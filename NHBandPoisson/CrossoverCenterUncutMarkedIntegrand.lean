module

public import NHBandPoisson.CrossoverCenterMarkedIntegrand
public import NHBandPoisson.CrossoverCenterWishartTiltedTube
public import NHBandPoisson.CrossoverSchurDeterminantIntegration

/-! Contractive clipping and its error on the exact marked physical
integrand. -/

@[expose] public noncomputable section

open Matrix
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "Ω[" k "," l "]" => (J[l]→G[k])
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × Ω[k,l]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ

def crossoverCenterUncutMarkedIntegrand {k l : ℕ} (W : ℕ) (d : F[k]→ℂ)
    (a : G[k]) (v : I[k]) (Z : V[k,l]) (R : S[k,l]) (x : X[k,l]) : ℂ :=
  let A := schurFlagUpperOfSpectral d v
  let Y := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z)
  let φ := ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W 0
    (ginibreCyclicCoordinateMatrix Z)
  let p := compactPhaseCharacter 1 φ.im*crossoverSourceCompactFlatPhase 0 Z
  let e := crossoverCenterPhysicalEdgeRatioPhaseRemoved
    (ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout x)) (crossoverCenterPhysicalAngularLog a Z)
  let S := crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1)) R Y *
    (Real.exp (-crossoverSourcePositiveFiniteCost W A x):ℂ)
  let B := crossoverCenterPhysicalBorderDeterminant x Y R (W:ℝ) (diagonal d) A
  (crossoverCenterWishartFieldDetPower (k+1) R).toReal • (p*(S*B)*e)

theorem norm_crossoverComplexClip_sub_le_of_near_inactive {r : ℝ} (hr : 0<r)
    (z w : ℂ) (hw : ‖w‖≤r) : ‖crossoverComplexClip r hr z-z‖≤3*‖z-w‖ := by
  have h := (lipschitzWith_crossoverComplexClip hr).dist_le_mul z w
  rw [crossoverComplexClip_eq_self_of_norm_le hr hw,dist_eq_norm,dist_eq_norm] at h
  rw [show crossoverComplexClip r hr z-z=(crossoverComplexClip r hr z-w)+(w-z) by ring]
  have h' : ‖crossoverComplexClip r hr z-w‖≤(2:ℝ)*‖z-w‖ := by exact_mod_cast h
  calc
    _ ≤ ‖crossoverComplexClip r hr z-w‖+‖w-z‖ := norm_add_le _ _
    _ ≤ (2:ℝ)*‖z-w‖+‖z-w‖ := add_le_add h' (norm_sub_rev w z).le
    _ = _ := by ring

theorem norm_crossoverCenterBoundedMarkedIntegrand_mul_angular_le_uncut
    {k l : ℕ} {Ω : Type*} (W : ℕ) (d : F[k]→ℂ) (a : G[k]) (u : I[k])
    (Z : Ω→V[k,l]) (v : (Ω×S[k,l])×X[k,l])
    {r₁ r₃ : ℝ} (h₁ : 0<r₁) (h₃ : 0<r₃)
    (g : ℂ) (hg : ‖g‖≤1) (f : ℂ→ᵇℂ) (hf : ∀ z,‖f z‖≤‖z‖) :
    let p (ω : Ω) := compactPhaseCharacter 1
      (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W 0
        (ginibreCyclicCoordinateMatrix (Z ω))).im*crossoverSourceCompactFlatPhase 0 (Z ω)
    ‖(crossoverCenterWishartFieldDetPower (k+1) v.1.2).toReal •
      (g*crossoverCenterBoundedMarkedIntegrand W d Z p (crossoverComplexClip r₁ h₁)
        f (crossoverComplexClip r₃ h₃) a (schurFlagUpperOfSpectral d u) v)‖≤
    ‖crossoverCenterUncutMarkedIntegrand W d a u (Z v.1.1) v.1.2 v.2‖ := by
  intro p
  let T := schurFlagUpperOfSpectral d u
  let Y := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements (Z v.1.1))
  let s := crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1)) v.1.2 Y *
    (Real.exp (-crossoverSourcePositiveFiniteCost W T v.2):ℂ)
  let b := crossoverCenterPhysicalBorderDeterminant v.2 Y v.1.2 W (diagonal d) T
  let e := crossoverCenterPhysicalEdgeRatioPhaseRemoved
    (ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout v.2))
    (crossoverCenterPhysicalAngularLog a (Z v.1.1))
  let m := (crossoverCenterWishartFieldDetPower (k+1) v.1.2).toReal
  change ‖m • (g*(p v.1.1*(crossoverComplexClip r₁ h₁ s*f b)*crossoverComplexClip r₃ h₃ e))‖≤
    ‖m • (p v.1.1*(s*b)*e)‖
  simp only [norm_smul,norm_mul]
  refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) hg).trans ?_) (norm_nonneg _)
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (norm_crossoverComplexClip_le h₃ _) (norm_nonneg _) (by positivity)
  exact mul_le_mul (norm_crossoverComplexClip_le h₁ _) (hf _) (norm_nonneg _) (norm_nonneg _)

theorem norm_crossoverCenterBoundedMarkedIntegrand_sub_uncut_le
    {k l : ℕ} {Ω : Type*} (W : ℕ) (d : F[k]→ℂ) (a : G[k]) (u : I[k])
    (Z : Ω→V[k,l]) (v : (Ω×S[k,l])×X[k,l])
    {r₁ r₂ r₃ : ℝ} (h₁ : 0<r₁) (h₂ : 0<r₂) (h₃ : 0<r₃)
    (w : ℂ) (hw : ‖w‖≤r₁) :
    let T := schurFlagUpperOfSpectral d u
    let Y := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements (Z v.1.1))
    let s := crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1)) v.1.2 Y *
      (Real.exp (-crossoverSourcePositiveFiniteCost W T v.2):ℂ)
    let b := crossoverCenterPhysicalBorderDeterminant v.2 Y v.1.2 W (diagonal d) T
    let e := crossoverCenterPhysicalEdgeRatioPhaseRemoved
      (ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout v.2))
        (crossoverCenterPhysicalAngularLog a (Z v.1.1))
    let p (ω : Ω) := compactPhaseCharacter 1
      (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W 0
        (ginibreCyclicCoordinateMatrix (Z ω))).im*crossoverSourceCompactFlatPhase 0 (Z ω)
    let m := (crossoverCenterWishartFieldDetPower (k+1) v.1.2).toReal
    ‖b‖≤r₂ → ‖e‖≤r₃ →
    ‖m • crossoverCenterBoundedMarkedIntegrand W d Z p (crossoverComplexClip r₁ h₁)
        (crossoverComplexClip r₂ h₂) (crossoverComplexClip r₃ h₃) a T v -
      crossoverCenterUncutMarkedIntegrand W d a u (Z v.1.1) v.1.2 v.2‖≤
    m*(‖p v.1.1‖*(3*‖s-w‖*‖b‖)*‖e‖) := by
  intro T Y s b e p m hb he
  change ‖m • (p v.1.1*(crossoverComplexClip r₁ h₁ s*crossoverComplexClip r₂ h₂ b)*
    crossoverComplexClip r₃ h₃ e)-m • (p v.1.1*(s*b)*e)‖≤_
  rw [crossoverComplexClip_eq_self_of_norm_le h₂ hb,crossoverComplexClip_eq_self_of_norm_le h₃ he,
    ← smul_sub,show p v.1.1*(crossoverComplexClip r₁ h₁ s*b)*e-p v.1.1*(s*b)*e =
      p v.1.1*((crossoverComplexClip r₁ h₁ s-s)*b)*e by ring,norm_smul,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simp only [norm_mul]
  gcongr
  exact norm_crossoverComplexClip_sub_le_of_near_inactive h₁ s w hw

end NHBandPoisson
