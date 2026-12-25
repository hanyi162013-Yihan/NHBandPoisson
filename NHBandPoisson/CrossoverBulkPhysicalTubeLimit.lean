module

public import NHBandPoisson.CrossoverBulkPhysicalFiniteComparison
public import NHBandPoisson.CrossoverBulkPinnedLagTrace

/-! The physical trace and local response comparisons apply to
the actual traceless Schur source on regular bulk tubes. -/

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

set_option maxHeartbeats 1500000 in
theorem tendsto_sub_det_crossoverBulkPhysicalCalibratedPerturbation_on_tube
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U) (R : ∀ n,J[l n]→M)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D₀ B₀ : M) (hDt : D₀.trace=0) (hBt : B₀.trace=0) {K : ℝ}
    (hK : 0≤K) (hD : ‖D₀‖≤K) (hB : ‖B₀‖≤K)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n) :
    let L n := (l n+1:ℝ)
    let σ n := (Real.sqrt (L n*W n))⁻¹
    let r n := 1-‖a n‖^2
    let b₀ n := (Real.sqrt ((3/2)*r n):ℂ)
    let c n := Real.sqrt (crossoverBrownianTime ((L n/W n)/r n))/L n
    let h n := ginibreFramePhysicalPrefix (x n)
    let G n := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward (x n))
      (ginibrePhysicalFrameForward (x n)) (R n) (y n) (a n)
    let Q n := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (h n)
    let Y n := ginibreRingResidualBySite (Q n) ((σ n:ℂ) • B₀) D₀ (σ n)*ginibreRingCutAmplitudeTransfer (Q n)
    let T := crossoverTensorSource D₀ B₀
    let V n := crossoverPhysicalNormalWeight (x n) (y n)
    let Q' n := crossoverPhysicalInverseWeight (x n) (y n)
    let D n := crossoverIdealBalancedPhysical (crossoverBalancedCausalKernel T (V n) (Q' n) (c n))
      (V n) (Q' n)
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    (∃ η : ℕ→ℝ,Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,0≤η n ∧ ∀ i j,‖(G n-F₀ n) i j‖≤η n) →
    (∀ᶠ n in atTop,∀ i,‖h n i‖≤K ∧ ‖(h n i)⁻¹‖≤K) →
    (∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n) →
    (∀ᶠ n in atTop,∀ i,
      let Fsite := ginibreFrameSiteMass (h n)
      let S := (∑ j,ginibreRingOrdinaryWeight i j • Fsite j : M)
      ‖Fsite i‖≤K ∧ IsUnit S.det ∧ ‖S⁻¹‖≤K) →
    Tendsto (fun n ↦ (1+crossoverPhysicalCalibratedPerturbation (x n) (y n) (G n) (Y n)
      (r n) (b₀ n)).det-(1+D n).det) atTop (𝓝 0) := by
  intro L σ r b₀ c h G Q Y T V Q' D F₀ hSmall hTube hSteps hGram
  have hL (n : ℕ) : 0<L n := by unfold L; positivity
  let K' := max 1 K
  let B := max 1 (τ+1)
  let M₀ := Real.sqrt B
  have hScale : ∀ᶠ n in atTop,σ n≤M₀/L n := by
    filter_upwards [hTime.eventually_le_const (lt_add_one τ)] with n hn
    apply (le_div_iff₀ (hL n)).mpr
    rw [mul_comm,show L n*σ n=Real.sqrt (L n/W n) from crossover_microscopic_scale (hL n) (hW n)]
    exact Real.sqrt_le_sqrt (hn.trans (le_max_right _ _))
  let Q₀ n := ginibreRingAmplitudeFrameFromHeights (h n)
  have hT : ∀ᶠ n in atTop,∀ i,
      let Hi := ginibreRingBlockRows (Q₀ n) i
      let S := (∑ j,ginibreRingOrdinaryWeight i j •
        ((ginibreRingBlockRows (Q₀ n) j)ᴴ*ginibreRingBlockRows (Q₀ n) j) : M)
      IsUnit Hi.det ∧ ‖Hi‖≤K' ∧ ‖Hi⁻¹‖≤K' ∧ IsUnit S.det ∧ ‖S⁻¹‖≤K' := by
    filter_upwards [hTube,hGram] with n hn hg i
    simp only [Q₀,ginibreRingBlockRows_amplitudeFrame,Matrix.det_conjTranspose,
      Matrix.l2_opNorm_conjTranspose,← Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_conjTranspose]
    exact ⟨(ginibreFramePhysicalPrefix_isUnit_det (x n) i).star,
      (hn i).1.trans (le_max_right _ _), (hn i).2.trans (le_max_right _ _),
      (hg i).2.1,(hg i).2.2.trans (le_max_right _ _)⟩
  have hOsc (m : ℕ) (d : ℝ) (hd : 0<d) :
      ∀ᶠ n in atTop,∀ i j,cyclicBlockDistance i j≤m →
        ‖ginibreRingBlockRows (Q₀ n) i-ginibreRingBlockRows (Q₀ n) j‖≤d ∧
        ‖(y n i).val-(y n j).val‖≤d := by
    let C := max 1 (4*K)
    have hC : 0≤C := zero_le_one.trans (le_max_left _ _)
    have hE : Tendsto (fun n ↦ (C*s n)*(m:ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using ((hs.const_mul C).mul_const (m:ℝ))
    filter_upwards [hTube,hSteps,hs.eventually_le_const (by norm_num : (0:ℝ)<1/8),
      hE.eventually_le_const hd] with n hn hStep hsn he i j hij
    have hPositive (t : J[l n]) : ‖h n (finRotate (l n+1) t)-h n t‖≤C*s n := by
      have hh := norm_ginibreFramePhysicalPrefix_step_le (x n) (fun j ↦ (hStep j).1.trans hsn) t
      refine hh.trans ?_
      have h' := mul_le_mul (hn t).1 (mul_le_mul_of_nonneg_left (hStep t).1 (by norm_num : (0:ℝ)≤4))
        (by positivity [ginibreFrameCoordinateSize_nonneg (ginibreFrameClosedTangentField (x n) t)]) hK
      exact h'.trans ((show K*(4*s n)=(4*K)*s n by ring).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hs₀ n)))
    have hCompact (t : J[l n]) : ‖(y n (finRotate (l n+1) t)).val-(y n t).val‖≤C*s n :=
      (hStep t).2.trans (le_mul_of_one_le_left (hs₀ n) (le_max_left _ _))
    have hNear : (cyclicBlockDistance i j:ℝ)≤(m:ℝ) := by exact_mod_cast hij
    have hNear' := mul_le_mul_of_nonneg_left hNear (mul_nonneg hC (hs₀ n))
    simp only [Q₀,ginibreRingBlockRows_amplitudeFrame,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
    exact ⟨(norm_sub_le_cyclicBlockDistance_mul_of_neighbor (h n) (C*s n) hPositive i j).trans
      (hNear'.trans he),
      (norm_sub_le_cyclicBlockDistance_mul_of_neighbor (fun t ↦ (y n t).val) (C*s n) hCompact i j).trans
        (hNear'.trans he)⟩
  have hTrace : Tendsto (fun n ↦ ((G n)⁻¹*crossoverPhysicalGaugedResidual (y n) (Y n)).trace)
      atTop (𝓝 0) := by
    have he (n : ℕ) : Q n=ginibreRingFrameNormalScale (l n) • Q₀ n := rfl
    simp only [Y,he,G]
    exact tendsto_trace_crossoverPhysicalPinnedResidual_of_slow_frames l hl a hδ (le_max_left _ _)
      (show 0≤M₀ from Real.sqrt_nonneg _) (.of_forall hSize) (.of_forall ha)
      (fun n ↦ ginibrePhysicalFrameBackward (x n)) (fun n ↦ ginibrePhysicalFrameForward (x n)) R y Q₀
      (fun n ↦ ginibreRingFrameNormalScale (l n)) (fun n ↦ ginibreRingFrameNormalScale_ne_zero (l n))
      B₀ D₀ (hB.trans (le_max_right _ _)) (hD.trans (le_max_right _ _)) hBt hDt σ
      (fun n ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)) hScale hSmall hT hOsc
  exact tendsto_sub_det_crossoverPhysicalCalibratedPerturbation_on_tube_of_trace l hl hSize
    a hδ ha x y R W hW hWidth hTime D₀ B₀ hK hD hB s hs hs₀ hSmall hTrace hTube hSteps hGram

end NHBandPoisson
