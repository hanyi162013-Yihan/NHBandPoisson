module

public import NHBandPoisson.CrossoverBulkPhysicalTubeLimit
public import NHBandPoisson.CrossoverBulkPhysicalSmallSteps
public import NHBandPoisson.CrossoverCenterPhysicalUniformDeterminant

/-! The sampled causal determinant at effective width approximates the
calibrated physical determinant with the exact microscopic radial shift. -/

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

def crossoverBulkPhysicalBorderDeterminant (a : ℂ) (z : F→ℂ) (x : X[l])
    (y : J[l]→U) (R : J[l]→M) (W : ℝ) (D B : M) : ℂ :=
  let L := (l+1:ℝ)
  let σ := (Real.sqrt (L*W))⁻¹
  let r : ℝ := 1-‖a‖^2
  let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x)
    (ginibrePhysicalFrameForward x) (fun i ↦ R i-ginibreRingRadialShift z y i) y a
  let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Z := ginibreRingResidualBySite Q ((σ:ℂ) • B) D σ*ginibreRingCutAmplitudeTransfer Q
  (1+crossoverPhysicalCalibratedPerturbation x y G Z (r:ℂ) (Real.sqrt ((3/2)*r):ℂ)).det

set_option maxHeartbeats 6800000 in
theorem tendsto_sub_det_crossoverBulkPhysicalCalibratedPerturbation_sampled
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (z : ℕ→F→ℂ) (hz : ∀ ε>0,∀ᶠ n in atTop,∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤ε)
    (x : ∀ n,X[l n]) (u₀ : ℕ→U) (γ : ∀ n,J[l n]→U) (R : ∀ n,J[l n]→M)
    (hClosed : ∀ᶠ n in atTop,ginibreOrderedFinProduct (γ n)=1)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D B : M) (hDt : D.trace=0) (hBt : B.trace=0) {K : ℝ} (hK : 0≤K)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n)
    (hTube : ∀ᶠ n in atTop,∀ i,‖ginibreFramePhysicalPrefix (x n) i‖≤K ∧
      ‖(ginibreFramePhysicalPrefix (x n) i)⁻¹‖≤K)
    (hSteps : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(γ n i).val-1‖≤s n) :
    let y n := ginibreClosedHeightReadout (u₀ n) (γ n)
    Tendsto (fun n ↦ crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n) (y n) (R n)
      (W n) D B-crossoverCenterPhysicalSampledDeterminant (x n) (u₀ n) (γ n)
        (W n*(1-‖a n‖^2)) D B) atTop (𝓝 0) := by
  intro y
  let K' := K+2*K^2+‖D‖+‖B‖
  have hK' : 0≤K' := by unfold K'; positivity
  have hD' : ‖D‖≤K' := by unfold K'; linarith only [hK,sq_nonneg K,norm_nonneg B]
  have hB' : ‖B‖≤K' := by unfold K'; linarith only [hK,sq_nonneg K,norm_nonneg D]
  have hK₁ : K≤K' := by unfold K'; linarith only [sq_nonneg K,norm_nonneg D,norm_nonneg B]
  have hK₂ : 2*K^2≤K' := by unfold K'; linarith only [hK,norm_nonneg D,norm_nonneg B]
  have hFrame : ∀ᶠ n in atTop,∀ i,‖ginibreFramePhysicalPrefix (x n) i‖≤K' ∧
      ‖(ginibreFramePhysicalPrefix (x n) i)⁻¹‖≤K' :=
    hTube.mono fun n hn i ↦ ⟨(hn i).1.trans hK₁,(hn i).2.trans hK₁⟩
  have hLocal : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n := by
    filter_upwards [hSteps,hClosed] with n hn hc
    exact fun i ↦ ⟨(hn i).1,(hn i).2.1,
      (norm_ginibreClosedHeightReadout_rotate_sub (u₀ n) (γ n) hc i).trans_le (hn i).2.2⟩
  have hPertLim : Tendsto (fun n ↦ (8*K^4)*s n) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hs.const_mul (8*K^4)
  have hGram : ∀ᶠ n in atTop,∀ i,
      let F₀ := ginibreFrameSiteMass (ginibreFramePhysicalPrefix (x n))
      let S := (∑ j,ginibreRingOrdinaryWeight i j • F₀ j : M)
      ‖F₀ i‖≤K' ∧ IsUnit S.det ∧ ‖S⁻¹‖≤K' := by
    filter_upwards [hTube,hSteps,hs.eventually_le_const (by norm_num : (0:ℝ)<1/8),
      hPertLim.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n hn hd hs₁ hp
    intro i
    have hi := crossoverCenterPhysical_ordinary_covariance_le (x n) (hSize n) hK (hs₀ n)
      hn (fun j ↦ (hd j).1) hs₁ hp i
    exact ⟨hi.1.trans ((by linarith only [sq_nonneg K] : K^2≤2*K^2).trans hK₂),hi.2.1,hi.2.2.trans hK₂⟩
  have ha' (n : ℕ) : ‖a n‖≤1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [one_pow] using (show ‖a n‖^2≤1 by linarith only [hδ,ha n])
  obtain ⟨η,hη,hEntry⟩ := exists_crossoverBulkPhysicalBase_entry_envelope_of_small_steps
    l hSize a ha' z hz x y R s hs hLocal
  let R' n (i : J[l n]) := R n i-ginibreRingRadialShift (z n) (y n) i
  have hLimit := tendsto_sub_det_crossoverBulkPhysicalCalibratedPerturbation_on_tube l hl hSize
    a hδ ha x y R' W hW hWidth hTime D B hDt hBt hK' hD' hB' s hs hs₀
    ⟨η,hη,.of_forall hEntry⟩ hFrame (hLocal.mono fun _ h i ↦ ⟨(h i).1,(h i).2.2⟩) hGram
  refine hLimit.congr fun n ↦ ?_
  let T := crossoverTensorSource D B
  let V := crossoverPhysicalNormalWeight (x n) (y n)
  let Q := crossoverPhysicalInverseWeight (x n) (y n)
  let r : ℝ := 1-‖a n‖^2
  let c : ℂ := Real.sqrt (crossoverBrownianTime ((l n+1:ℝ)/(W n*r)))
  have hScale : ((Real.sqrt (crossoverBrownianTime (((l n+1:ℝ)/W n)/r))/(l n+1:ℝ):ℝ):ℂ)=
      ((1/(l n+1:ℝ):ℝ):ℂ)*c := by
    unfold c
    rw [div_div]
    push_cast
    ring
  have hSample : crossoverCenterPhysicalSampledDeterminant (x n) (u₀ n) (γ n) (W n*r) D B=
      (1+crossoverIdealBalancedPhysical
        (crossoverBalancedCausalKernel T V Q (((1/(l n+1:ℝ):ℝ):ℂ)*c)) V Q).det := by
    rw [det_one_add_crossoverIdealBalancedPhysical]
    exact crossoverPhysicalSampledDeterminant_eq_causal (x n) (u₀ n) (γ n) T c
  change crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n) (y n) (R n) (W n) D B -
    (1+crossoverIdealBalancedPhysical
      (crossoverBalancedCausalKernel T V Q ((Real.sqrt (crossoverBrownianTime (((l n+1:ℝ)/W n)/r))/(l n+1:ℝ):ℝ):ℂ))
      V Q).det = _
  rw [hScale,← hSample]

set_option maxHeartbeats 3600000 in
theorem eventually_crossoverBulkPhysicalBorderDeterminant_close_to_sampled
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (z : ℕ→F→ℂ) (hz : ∀ ε>0,∀ᶠ n in atTop,∀ j,‖z n j‖≤1 ∧ ‖z n j-a n‖≤ε)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D B : M) (hDt : D.trace=0) (hBt : B.trace=0) {K : ℝ} (hK : 0≤K)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ (u₀ : U) (x : X[l n]) (γ : J[l n]→U) (R : J[l n]→M),
      ginibreOrderedFinProduct γ=1 →
      (∀ i,‖ginibreFramePhysicalPrefix x i‖≤K ∧ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖≤K) →
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤s n ∧
        ‖R i-1‖≤s n ∧ ‖(γ i).val-1‖≤s n) →
      ‖crossoverBulkPhysicalBorderDeterminant (a n) (z n) x (ginibreClosedHeightReadout u₀ γ) R (W n) D B-
        crossoverCenterPhysicalSampledDeterminant x u₀ γ (W n*(1-‖a n‖^2)) D B‖<ε := by
  by_contra h
  have hBad := not_eventually.mp h
  push Not at hBad
  obtain ⟨f,hf,hWitness⟩ := extraction_of_frequently_atTop hBad
  have hf' := hf.tendsto_atTop
  choose u₀ x γ R hClosed hFrames hSteps hFar using hWitness
  have hZ : ∀ e>0,∀ᶠ n in atTop,∀ j,
      ‖(z ∘ f) n j‖≤1 ∧ ‖(z ∘ f) n j-(a ∘ f) n‖≤e := fun e he ↦ hf'.eventually (hz e he)
  have hT := tendsto_sub_det_crossoverBulkPhysicalCalibratedPerturbation_sampled (l ∘ f)
    (hl.comp hf') (fun n ↦ hSize (f n)) (a ∘ f) hδ (fun n ↦ ha (f n)) (z ∘ f) hZ x u₀ γ R
    (.of_forall hClosed) (W ∘ f) (fun n ↦ hW (f n)) (hWidth.comp hf') (hTime.comp hf')
    D B hDt hBt hK (s ∘ f) (hs.comp hf') (fun n ↦ hs₀ (f n)) (.of_forall hFrames) (.of_forall hSteps)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hT ε hε).exists
  exact (not_lt_of_ge (hFar n)) (by simpa only [dist_zero_right,Function.comp_apply] using hn)

end NHBandPoisson
