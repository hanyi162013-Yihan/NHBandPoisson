module

public import NHBandPoisson.CrossoverCenterPhysicalBaseFreeze
public import NHBandPoisson.CrossoverCenterPhysicalBorderBounds
public import NHBandPoisson.CrossoverCenterPhysicalCausalError
public import NHBandPoisson.CrossoverCenterPhysicalLocalResponses
public import NHBandPoisson.CrossoverPhysicalCenterBorderComparison
public import NHBandPoisson.CrossoverBulkPhysicalFiniteComparison

/-! The finite centered calibrated determinant and the sampled causal
determinant have vanishing difference on bounded regular physical tubes. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Kronecker Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "N" => P⊕P
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "HS" => ginibreComplexFrobeniusSq
local notation "RS" => crossoverRectangularFrobeniusSq

set_option maxHeartbeats 9000000 in
theorem tendsto_sub_det_crossoverCenterPhysicalCalibratedPerturbation_on_tube
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U) (R : ∀ n,J[l n]→M)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D₀ B₀ : M) {K : ℝ} (hK : 0≤K) (hD : ‖D₀‖≤K) (hB : ‖B₀‖≤K)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n) :
    let L n := (l n+1:ℝ)
    let σ n := (Real.sqrt (L n*W n))⁻¹
    let c n := Real.sqrt (crossoverBrownianTime (L n/W n))/L n
    let h n := ginibreFramePhysicalPrefix (x n)
    let G n := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward (x n))
      (ginibrePhysicalFrameForward (x n)) (R n) (y n) 0
    let Q n := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (h n)
    let Y n := ginibreRingResidualBySite (Q n) ((σ n:ℂ) • B₀) D₀ (σ n)*ginibreRingCutAmplitudeTransfer (Q n)
    let T := crossoverTensorSource D₀ B₀
    let V n := crossoverPhysicalNormalWeight (x n) (y n)
    let Q' n := crossoverPhysicalInverseWeight (x n) (y n)
    let D n := crossoverIdealBalancedPhysical (crossoverBalancedCausalKernel T (V n) (Q' n) (c n))
      (V n) (Q' n)
    (∀ᶠ n in atTop,∀ i,‖h n i‖≤K ∧ ‖(h n i)⁻¹‖≤K) →
    (∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n) →
    (∀ᶠ n in atTop,∀ i,
      let F₀ := ginibreFrameSiteMass (h n)
      let S := (∑ j,ginibreRingOrdinaryWeight i j • F₀ j : M)
      ‖F₀ i‖≤K ∧ IsUnit S.det ∧ ‖S⁻¹‖≤K) →
    Tendsto (fun n ↦ (1+crossoverPhysicalCalibratedPerturbation (x n) (y n) (G n) (Y n)
      1 (Real.sqrt (3/2:ℝ):ℂ)).det-(1+D n).det) atTop (𝓝 0) := by
  intro L σ c h G Q Y T V Q' D hTube hSteps hGram
  obtain ⟨η,hη,hη₀⟩ := exists_crossoverCenterPhysicalBase_entry_envelope_of_small_steps l x y R s hs hs₀ hSteps
  obtain ⟨K₀,hK₀,hBase,hFreeze⟩ :=
    exists_crossoverCenterPhysicalBase_inverse_freeze_of_small_steps l x y R s hs hs₀ hSteps
  have hTrace : Tendsto (fun n ↦ ((G n)⁻¹*crossoverPhysicalGaugedResidual (y n) (Y n)).trace) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hBase] with n hn
    exact (trace_crossoverPhysicalGaugedResidual_left_inverse_at_zero (y n)
      (ginibrePhysicalFrameBackward (x n)) (ginibrePhysicalFrameForward (x n)) (R n) (Y n) hn.1).symm
  have hResult := tendsto_sub_det_crossoverPhysicalCalibratedPerturbation_on_tube_of_trace
    l hl hSize (fun _ ↦ (0:ℂ)) zero_lt_one (fun _ ↦ by simp) x y R W hW hWidth hTime D₀ B₀ hK hD hB s hs hs₀
  simp only [norm_zero,zero_pow (by decide : 2≠0),sub_zero,mul_one,div_one,Complex.ofReal_one] at hResult
  exact hResult ⟨η,hη,.of_forall hη₀⟩ hTrace hTube
    (hSteps.mono fun n hn i ↦ ⟨(hn i).1,(hn i).2.2⟩) hGram

end NHBandPoisson
