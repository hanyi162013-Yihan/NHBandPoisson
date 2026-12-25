module

public import NHBandPoisson.CrossoverCenterPhysicalSampledComparison

/-! The physical-to-sampled determinant approximation is uniform over
bounded frames with uniformly shrinking local steps. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

def crossoverCenterPhysicalBorderDeterminant (x : X[l]) (y : J[l]→U) (R : J[l]→M)
    (W : ℝ) (D B : M) : ℂ :=
  let L := (l+1:ℝ)
  let σ := (Real.sqrt (L*W))⁻¹
  let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x)
    (ginibrePhysicalFrameForward x) R y 0
  let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Z := ginibreRingResidualBySite Q ((σ:ℂ) • B) D σ*ginibreRingCutAmplitudeTransfer Q
  (1+crossoverPhysicalCalibratedPerturbation x y G Z 1 (Real.sqrt (3/2:ℝ):ℂ)).det

def crossoverCenterPhysicalSampledDeterminant (x : X[l]) (u₀ : U) (γ : J[l]→U)
    (W : ℝ) (D B : M) : ℂ :=
  let d : ℂ := Real.sqrt (crossoverBrownianTime ((l+1:ℝ)/W))
  let E := crossoverPhysicalTensorPaths u₀ (crossoverTensorSource D B) d
    (crossoverPhysicalStateGram l (crossoverClosedTangentStatePath (k+1) l x))
    (crossoverCompactBridgeInterpolatedPath l γ)
  crossoverBlockEulerSampledDeterminant l E.1 E.2

set_option maxHeartbeats 4800000 in
theorem eventually_crossoverCenterPhysicalBorderDeterminant_close_to_sampled
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (u₀ : U) (D B : M) {K : ℝ} (hK : 0≤K)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ (x : X[l n]) (γ : J[l n]→U) (R : J[l n]→M),
      ginibreOrderedFinProduct γ=1 →
      (∀ i,‖ginibreFramePhysicalPrefix x i‖≤K ∧ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖≤K) →
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤s n ∧
        ‖R i-1‖≤s n ∧ ‖(γ i).val-1‖≤s n) →
      ‖crossoverCenterPhysicalBorderDeterminant x (ginibreClosedHeightReadout u₀ γ) R (W n) D B-
        crossoverCenterPhysicalSampledDeterminant x u₀ γ (W n) D B‖<ε := by
  by_contra h
  have hBad := not_eventually.mp h
  push Not at hBad
  obtain ⟨f,hf,hWitness⟩ := extraction_of_frequently_atTop hBad
  have hf' : Tendsto f atTop atTop := hf.tendsto_atTop
  choose x γ R hClosed hFrames hSteps hFar using hWitness
  have hT := tendsto_sub_det_crossoverCenterPhysicalCalibratedPerturbation_sampled (l ∘ f)
    (hl.comp hf') (fun n ↦ hSize (f n)) x u₀ γ R (.of_forall hClosed) (W ∘ f) (fun n ↦ hW (f n)) (hWidth.comp hf')
    (hTime.comp hf') D B hK (s ∘ f) (hs.comp hf') (fun n ↦ hs₀ (f n)) (.of_forall hFrames) (.of_forall hSteps)
  have hClose := Metric.tendsto_nhds.1 hT ε hε
  obtain ⟨n,hn⟩ := hClose.exists
  exact (not_lt_of_ge (hFar n)) (by simpa only [dist_zero_right,Function.comp_apply,crossoverCenterPhysicalBorderDeterminant, crossoverCenterPhysicalSampledDeterminant] using hn)

end NHBandPoisson
