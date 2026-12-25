module

public import NHBandPoisson.CrossoverCenterPhysicalFiniteComparison
public import NHBandPoisson.CrossoverCenterPhysicalCovariance
public import NHBandPoisson.CrossoverPhysicalSampledDeterminant

/-! Closed angular increments and bounded positive frames are sufficient
to compare the actual centered border with its sampled ODE readout. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

theorem norm_ginibreClosedHeightReadout_rotate_sub
    {l : ℕ} (u₀ : U) (γ : J[l]→U) (hγ : ginibreOrderedFinProduct γ=1) (i : J[l]) :
    ‖(ginibreClosedHeightReadout u₀ γ (finRotate (l+1) i)).val-
      (ginibreClosedHeightReadout u₀ γ i).val‖=‖(γ i).val-1‖ := by
  rw [ginibreClosedHeightReadout_rotate u₀ γ hγ i]
  let a := ginibreClosedHeightReadout u₀ γ i
  change ‖a.val*(γ i).val-a.val‖=_
  rw [show a.val*(γ i).val-a.val=a.val*((γ i).val-1) by rw [Matrix.mul_sub,Matrix.mul_one]]
  exact CStarRing.norm_coe_unitary_mul a ((γ i).val-1)

set_option maxHeartbeats 4600000 in
theorem tendsto_sub_det_crossoverCenterPhysicalCalibratedPerturbation_sampled
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (x : ∀ n,X[l n]) (u₀ : U) (γ : ∀ n,J[l n]→U) (R : ∀ n,J[l n]→M)
    (hClosed : ∀ᶠ n in atTop,ginibreOrderedFinProduct (γ n)=1)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D₀ B₀ : M) {K : ℝ} (hK : 0≤K)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n)
    (hTube : ∀ᶠ n in atTop,∀ i,‖ginibreFramePhysicalPrefix (x n) i‖≤K ∧
       ‖(ginibreFramePhysicalPrefix (x n) i)⁻¹‖≤K)
    (hSteps : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(γ n i).val-1‖≤s n) :
    let L n := (l n+1:ℝ)
    let σ n := (Real.sqrt (L n*W n))⁻¹
    let c n : ℂ := Real.sqrt (crossoverBrownianTime (L n/W n))
    let h n := ginibreFramePhysicalPrefix (x n)
    let y n := ginibreClosedHeightReadout u₀ (γ n)
    let G n := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward (x n))
      (ginibrePhysicalFrameForward (x n)) (R n) (y n) 0
    let Q n := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (h n)
    let Y n := ginibreRingResidualBySite (Q n) ((σ n:ℂ) • B₀) D₀ (σ n)*ginibreRingCutAmplitudeTransfer (Q n)
    let E n := crossoverPhysicalTensorPaths u₀ (crossoverTensorSource D₀ B₀) (c n)
      (crossoverPhysicalStateGram (l n) (crossoverClosedTangentStatePath (k+1) (l n) (x n)))
      (crossoverCompactBridgeInterpolatedPath (l n) (γ n))
    Tendsto (fun n ↦ (1+crossoverPhysicalCalibratedPerturbation (x n) (y n) (G n) (Y n)
      1 (Real.sqrt (3/2:ℝ):ℂ)).det-crossoverBlockEulerSampledDeterminant (l n) (E n).1 (E n).2)
      atTop (𝓝 0) := by
  intro L σ c h y G Q Y E
  let K' := K+2*K^2+‖D₀‖+‖B₀‖
  have hK' : 0≤K' := by unfold K'; positivity
  have hB' : ‖B₀‖≤K' := by unfold K'; linarith only [hK,sq_nonneg K,norm_nonneg D₀]
  have hD' : ‖D₀‖≤K' := by unfold K'; linarith only [hK,sq_nonneg K,norm_nonneg B₀]
  have hK₁ : K≤K' := by unfold K'; linarith only [sq_nonneg K,norm_nonneg D₀,norm_nonneg B₀]
  have hK₂ : 2*K^2≤K' := by unfold K'; linarith only [hK,norm_nonneg D₀,norm_nonneg B₀]
  have hFrame : ∀ᶠ n in atTop,∀ i,‖h n i‖≤K' ∧ ‖(h n i)⁻¹‖≤K' :=
    hTube.mono fun n hn i ↦ ⟨(hn i).1.trans hK₁,(hn i).2.trans hK₁⟩
  have hLocal : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n := by
    filter_upwards [hSteps,hClosed] with n hn hc
    intro i
    exact ⟨(hn i).1,(hn i).2.1,(norm_ginibreClosedHeightReadout_rotate_sub u₀ (γ n) hc i).trans_le (hn i).2.2⟩
  have hPertLim : Tendsto (fun n ↦ (8*K^4)*s n) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hs.const_mul (8*K^4)
  have hGram : ∀ᶠ n in atTop,∀ i,
      let F₀ := ginibreFrameSiteMass (h n)
      let S := (∑ j,ginibreRingOrdinaryWeight i j • F₀ j : M)
      ‖F₀ i‖≤K' ∧ IsUnit S.det ∧ ‖S⁻¹‖≤K' := by
    filter_upwards [hTube,hSteps,hs.eventually_le_const (by norm_num : (0:ℝ)<1/8),
      hPertLim.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n hn hd hs₁ hp
    intro i
    have hi := crossoverCenterPhysical_ordinary_covariance_le (x n) (hSize n) hK (hs₀ n)
      hn (fun j ↦ (hd j).1) hs₁ hp i
    exact ⟨hi.1.trans ((by linarith only [sq_nonneg K] : K^2≤2*K^2).trans hK₂),hi.2.1,hi.2.2.trans hK₂⟩
  have hLim := tendsto_sub_det_crossoverCenterPhysicalCalibratedPerturbation_on_tube l hl hSize x y R W hW hWidth
    hTime D₀ B₀ hK' hD' hB' s hs hs₀ hFrame hLocal hGram
  refine hLim.congr fun n ↦ ?_
  let T := crossoverTensorSource D₀ B₀
  let V := crossoverPhysicalNormalWeight (x n) (y n)
  let Q' := crossoverPhysicalInverseWeight (x n) (y n)
  let a := ((Real.sqrt (crossoverBrownianTime (L n/W n))/L n:ℝ):ℂ)
  have ha : a=((1/L n:ℝ):ℂ)*c n := by
    unfold a c
    push_cast
    ring
  have hEq := crossoverPhysicalSampledDeterminant_eq_causal (x n) u₀ (γ n) T (c n)
  have hSample : crossoverBlockEulerSampledDeterminant (l n) (E n).1 (E n).2=
      (1+crossoverIdealBalancedPhysical (crossoverBalancedCausalKernel T V Q' a) V Q').det := by
    rw [det_one_add_crossoverIdealBalancedPhysical,ha]
    exact hEq
  rw [hSample]

end NHBandPoisson
