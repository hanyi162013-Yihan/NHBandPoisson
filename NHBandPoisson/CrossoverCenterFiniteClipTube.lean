module

public import NHBandPoisson.CrossoverCenterFiniteSourceClip
public import NHBandPoisson.CrossoverSpatialCompactPinComparison
public import NHBandPoisson.CrossoverCenterPhysicalEdgeEnergy
public import NHBandPoisson.CrossoverCenterPhysicalBorderBound
public import NHBandPoisson.CrossoverSpatialMicroscopicEnergyTail

/-! On a fixed height, strict-entry, and energy region the border and
edge are bounded independently of the mesh. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "R[" k "," l "]" => (J[l]→M[k])
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)

set_option maxHeartbeats 4600000 in
theorem exists_crossoverCenterFiniteClipTube_border_edge_bounds
    (k : ℕ) {H K E D₀ A₀ : ℝ} (hH : 0<H) (_hK : 0≤K) (_hE : 0≤E)
    (hD₀ : 0≤D₀) (hA₀ : 0≤A₀) :
    ∃ r B BEdge : ℝ, 0<r ∧ 0<B ∧ 0<BEdge ∧
    ∀ {l W : ℕ},3≤l+1→0<W→(l+1:ℝ)/W≤A₀ →
      ∀ (d : F[k]→ℂ) (v : I[k]) (x : X[k,l]) (a : G[k]) (Z : V[k,l]) (R : R[k,l]),
      let γ := crossoverCompactDecodedChartIncrements Z
      let Y := ginibreClosedHeightReadout a γ
      let T := schurFlagUpperOfSpectral d v
      ‖diagonal d‖≤D₀ → ‖v‖≤K →
      ginibreOrderedFinProduct γ=1 →
      (∀ i, ‖ginibreFrameAnchoredPrefix x i‖≤H ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖≤H) →
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤r) →
      (∀ i,‖ginibreCyclicCoordinateMatrix Z i‖≤r) →
      (∀ i,‖R i-1‖≤r) → (∀ i,‖(γ i).val-1‖≤r) →
      crossoverSpatialMicroscopicEnergy k l 1 1 x Y≤E →
      ‖crossoverCenterPhysicalBorderDeterminant x Y R W (diagonal d) T‖≤B ∧
      ‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (ginibreFrameClosedTangentField x)
        (crossoverCenterPhysicalAngularLog a Z)‖≤BEdge := by
  let A := (k+1:ℝ)*max D₀ K
  have hA : D₀≤A := (le_max_left _ _).trans (le_mul_of_one_le_left
    (hD₀.trans (le_max_left _ _)) (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
  obtain ⟨r₁,B,hr₁,hB,HB⟩ :=
    exists_norm_crossoverCenterPhysicalBorderDeterminant_le_on_regularChart k (D₀:=A) hH hA₀
  obtain ⟨r₂,C,hr₂,hC,HE⟩ :=
    exists_norm_crossoverCenterPhysicalEdgeRatioPhaseRemoved_le_physicalEnergy k
  refine ⟨min r₁ r₂,B,Real.exp (C*E),lt_min hr₁ hr₂,hB,Real.exp_pos _,?_⟩
  intro l W hL hW hAspect d v x a Z R γ Y T hd hv hγ hh hx hz hR hY hEnergy
  have hT : ‖T‖≤A := (norm_schurFlagUpperOfSpectral_le k d v).trans
    (mul_le_mul_of_nonneg_left (max_le_max hd hv) (by positivity))
  have hB' := HB hL x Y R (diagonal d) T (Nat.cast_pos.mpr hW) hAspect (hd.trans hA) hT hh
    (fun i ↦ (hx i).trans (min_le_left _ _)) (fun i ↦ (hR i).trans (min_le_left _ _))
    (fun i ↦ by rw [norm_ginibreClosedHeightReadout_rotate_sub a γ hγ]; exact (hY i).trans (min_le_left _ _))
  have hEdge := HE hL x a Z (fun i ↦ (hx i).trans (min_le_right _ _))
    (fun i ↦ (hz i).trans (min_le_right _ _))
  refine ⟨hB',hEdge.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hC))⟩
  let P := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
  let E₀ := ∑ i,ginibreAngularStepEnergy (γ i)
  have hGap : (∑ i,ginibreRingAngularGap Y i)=2*E₀ := by
    rw [sum_ginibreRingAngularGap_eq_twice_totalStepEnergy]
    have hi : ginibreRingAngularIncrement Y=γ := funext (ginibreRingAngularIncrement_eq_of_closedChart a Z hγ)
    rw [hi]
    rfl
  change P+E₀≤E
  change 1*P+1*∑ i,ginibreRingAngularGap Y i≤E at hEnergy
  rw [one_mul,one_mul,hGap] at hEnergy
  have hE₀ : 0≤E₀ := Finset.sum_nonneg fun _ _ ↦ ginibreAngularStepEnergy_nonneg _
  linarith

end NHBandPoisson
