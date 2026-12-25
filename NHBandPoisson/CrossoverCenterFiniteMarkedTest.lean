module

public import NHBandPoisson.CrossoverCenterUncutMarkedIntegrand
public import NHBandPoisson.CrossoverCenterWishartTiltIntegral
public import NHBandPoisson.CrossoverCompactBridgeInterpolatedPath

/-! The finite bounded test with the angular path multiplier and the
rank Wishart weight used in the retained integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "R[" k "," l "]" => (J[l]→M[k])
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))

def crossoverCenterOrdinaryChartPhase {k l : ℕ} (W : ℕ) (Z : V[k,l]) : ℂ :=
  compactPhaseCharacter 1
    (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W 0
      (ginibreCyclicCoordinateMatrix Z)).im*crossoverSourceCompactFlatPhase 0 Z

theorem measurable_crossoverCenterOrdinaryChartPhase {k l : ℕ} (W : ℕ) :
    Measurable (crossoverCenterOrdinaryChartPhase (k:=k) (l:=l) W) := by
  have hφ := Complex.continuous_im.measurable.comp
    (measurable_crossoverCompactChartAction_comp (l:=l) W 0 (fun z : V[k,l] ↦ z) measurable_id)
  exact ((measurable_compactPhaseCharacter 1).comp hφ).mul (measurable_crossoverSourceCompactFlatPhase 0)

theorem norm_crossoverCenterOrdinaryChartPhase_le {k l : ℕ} (W : ℕ) (Z : V[k,l]) :
    ‖crossoverCenterOrdinaryChartPhase W Z‖≤1 := by
  have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
  simp only [crossoverCenterOrdinaryChartPhase,norm_mul,norm_compactPhaseCharacter,
    norm_crossoverSourceCompactFlatPhase _ _ hG,one_mul,le_rfl]

def crossoverCenterFiniteMarkedTest {k l : ℕ} {Ω : Type*}
    (W : ℕ) (d : F[k]→ℂ) (Z : Ω→V[k,l])
    (g : G[k]→P[k]→ᵇℂ) (clip f fEdge : ℂ→ᵇℂ)
    (z : (G[k]×I[k])×((Ω×R[k,l])×X[k,l])) : ℂ :=
  g z.1.1 (crossoverCompactBridgeInterpolatedPath l (crossoverCompactDecodedChartIncrements (Z z.2.1.1))) *
    crossoverCenterBoundedMarkedIntegrand W d Z (crossoverCenterOrdinaryChartPhase W ∘ Z)
      clip f fEdge z.1.1 (schurFlagUpperOfSpectral d z.1.2) z.2

set_option maxHeartbeats 3500000 in
theorem measurable_crossoverCenterFiniteMarkedTest {k l : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (W : ℕ) (d : F[k]→ℂ) (Z : Ω→V[k,l]) (hZ : Measurable Z)
    (g : G[k]→P[k]→ᵇℂ) (hg : Measurable (fun z : G[k]×P[k] ↦ g z.1 z.2))
    (clip f fEdge : ℂ→ᵇℂ) :
    Measurable (crossoverCenterFiniteMarkedTest W d Z g clip f fEdge) := by
  let α := (G[k]×I[k])×((Ω×R[k,l])×X[k,l])
  let P₀ (z : α) := crossoverCompactBridgeInterpolatedPath l
    (crossoverCompactDecodedChartIncrements (Z z.2.1.1))
  have hP₀ : Measurable P₀ :=
    (measurable_crossoverCompactBridgeInterpolatedPath _).comp
      ((measurable_crossoverCompactDecodedChartIncrements.comp hZ).comp measurable_snd.fst.fst)
  have hG : Measurable (fun z : α ↦ g z.1.1 (P₀ z)) :=
    hg.comp (measurable_fst.fst.prodMk hP₀)
  have hA : Measurable (fun z : G[k]×I[k] ↦ schurFlagUpperOfSpectral d z.2) :=
    (continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_snd :
      Continuous (fun z : G[k]×I[k] ↦ (d,z.2)))).measurable
  exact hG.mul (measurable_crossoverCenterBoundedMarkedIntegrand W d Z
    (crossoverCenterOrdinaryChartPhase W ∘ Z) hZ ((measurable_crossoverCenterOrdinaryChartPhase W).comp hZ)
    clip f fEdge Prod.fst (fun z : G[k]×I[k] ↦ schurFlagUpperOfSpectral d z.2) measurable_fst hA)

theorem norm_crossoverCenterFiniteMarkedTest_le {k l : ℕ} {Ω : Type*}
    (W : ℕ) (d : F[k]→ℂ) (Z : Ω→V[k,l]) (g : G[k]→P[k]→ᵇℂ)
    (hg : ∀ a,‖g a‖≤1) (clip f fEdge : ℂ→ᵇℂ)
    (z : (G[k]×I[k])×((Ω×R[k,l])×X[k,l])) :
    ‖crossoverCenterFiniteMarkedTest W d Z g clip f fEdge z‖≤‖clip‖*‖f‖*‖fEdge‖ := by
  unfold crossoverCenterFiniteMarkedTest
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ((g z.1.1).norm_coe_le_norm _ |>.trans (hg _))).trans ?_
  exact norm_crossoverCenterBoundedMarkedIntegrand_le _ _ _ _ _ _ _ _ _ _
    (norm_crossoverCenterOrdinaryChartPhase_le W _)

end NHBandPoisson
