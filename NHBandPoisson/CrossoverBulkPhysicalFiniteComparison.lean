module

public import NHBandPoisson.CrossoverPhysicalBaseLimit
public import NHBandPoisson.CrossoverBulkPinnedLagTrace
public import NHBandPoisson.CrossoverCenterPhysicalBorderBounds
public import NHBandPoisson.CrossoverCenterPhysicalCausalError
public import NHBandPoisson.CrossoverCenterPhysicalLocalResponses
public import NHBandPoisson.CrossoverPhysicalCenterBorderComparison
public import NHBandPoisson.CrossoverPhysicalCompactDeterminant

/-! On a bounded physical tube the calibrated bulk determinant approaches
the causal determinant at the effective aspect ratio. -/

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
theorem tendsto_sub_det_crossoverPhysicalCalibratedPerturbation_on_tube_of_trace
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U) (R : ∀ n,J[l n]→M)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D₀ B₀ : M) {K : ℝ} (hK : 0≤K) (hD : ‖D₀‖≤K) (hB : ‖B₀‖≤K)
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
    Tendsto (fun n ↦ ((G n)⁻¹*crossoverPhysicalGaugedResidual (y n) (Y n)).trace) atTop (𝓝 0) →
    (∀ᶠ n in atTop,∀ i,‖h n i‖≤K ∧ ‖(h n i)⁻¹‖≤K) →
    (∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n) →
    (∀ᶠ n in atTop,∀ i,
      let F₀ := ginibreFrameSiteMass (h n)
      let S := (∑ j,ginibreRingOrdinaryWeight i j • F₀ j : M)
      ‖F₀ i‖≤K ∧ IsUnit S.det ∧ ‖S⁻¹‖≤K) →
    Tendsto (fun n ↦ (1+crossoverPhysicalCalibratedPerturbation (x n) (y n) (G n) (Y n)
      (r n) (b₀ n)).det-(1+D n).det) atTop (𝓝 0) := by
  intro L σ r b₀ c h G Q Y T V Q' D F₀ hSmall hTrace hTube hSteps hGram
  let P₀ n := crossoverPhysicalBalancedFrame (h n) (y n) (b₀ n)
  let S₀ n := crossoverPhysicalZeroMode (l:=l n) (k:=k) (r n)
  let C₀ n := ginibreRingCausalAmplitudeResidual (Q n) ((σ n:ℂ) • B₀) D₀ (σ n)
  let C n := crossoverPhysicalGaugedResidual (y n) (C₀ n)
  let E n := crossoverPhysicalGaugedResidual (y n) (Y n)
  let B n := crossoverBalancedCausalDiagonal T (V n) (c n)
  let D' n := crossoverIdealBalancedPhysical (crossoverBalancedCutKernel T (V n) (Q' n) (c n))
    (V n) (Q' n)
  let N₀ n := (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary (y n))).val*
    crossoverPhysicalRawNormals (x n)
  let T₀ n := Matrix.fromBlocks ((r n:ℂ) • (1:H)) 0 0 (((2/3:ℂ)*b₀ n) • (1:H))
  have hL (n : ℕ) : 0<L n := by unfold L; positivity
  have hr (n : ℕ) : 0<r n := hδ.trans_le (ha n)
  have hr₁ (n : ℕ) : r n≤1 := sub_le_self _ (sq_nonneg _)
  have hsB (n : ℕ) : 0<Real.sqrt ((3/2)*r n) := Real.sqrt_pos.mpr (by positivity [hr n])
  have hB₀ (n : ℕ) : b₀ n≠0 := Complex.ofReal_ne_zero.mpr (hsB n).ne'
  obtain ⟨η,hη,hη₀⟩ := hSmall
  obtain ⟨K₀,hK₀,hBase,hFreeze⟩ :=
    exists_crossoverPhysicalBase_inverse_freeze l a hδ ha
      (fun n ↦ ginibrePhysicalFrameBackward (x n)) (fun n ↦ ginibrePhysicalFrameForward (x n))
      R y η hη (hη₀.mono fun _ h ↦ h.1) (hη₀.mono fun _ h ↦ h.2)
  have hFrame (n : ℕ) (hn : ∀ i,‖h n i‖≤K ∧ ‖(h n i)⁻¹‖≤K) (i : J[l n]) :
      ‖crossoverPhysicalCausalTopFrame (h n i)‖≤K ∧
        ‖(crossoverPhysicalCausalTopFrame (h n i))⁻¹‖≤K := by
    constructor
    · exact (crossoverPhysicalFrameResponse_bounds (h n) (y n) T hK hn i i).1
    · unfold crossoverPhysicalCausalTopFrame
      rw [Matrix.inv_kronecker,inv_one,← Matrix.conjTranspose_nonsing_inv]
      exact (l2_norm_ginibreKronecker_one_le (h n i)⁻¹ᴴ).trans
        (by rw [Matrix.l2_opNorm_conjTranspose]; exact (hn i).2)
  let C₁ := 2*((Fintype.card P:ℝ)^2*(4*(((k+1:ℝ)^4*K^2*(K+K^3))+K^2*‖T‖)^2))
  have hErr : Tendsto (fun n ↦ HS (E n-C n)) atTop (𝓝 0) := by
    have hLim : Tendsto (fun n ↦ C₁/W n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hWidth
    refine squeeze_zero' (.of_forall fun _ ↦ ginibreComplexFrobeniusSq_nonneg _) ?_ hLim
    filter_upwards [hTube,hGram] with n hn hF
    have hBridge := ginibreComplexFrobeniusSq_crossoverCenterPhysicalCausal_error_le (x n) (hSize n)
      (y n) D₀ B₀ (hW n) hK hD hB (fun i ↦ (hF i).1) (fun i ↦ (hF i).2.1)
      (fun i ↦ (hF i).2.2) (hFrame n hn)
    exact hBridge.trans_eq (by unfold C₁; ring)
  have hResponses := tendsto_crossoverPhysicalFlatResponses_of_small_steps l hl hSize x y a
    W hW hTime hδ ha hK D₀ B₀ s hs hs₀ hTube
    (hSteps.mono fun n hn i ↦ (hn i).1) (hSteps.mono fun n hn i ↦ (hn i).2)
  let A := max 1 (τ+1)
  have hA : 0≤A := zero_le_one.trans (le_max_left _ _)
  have hAspect : ∀ᶠ n in atTop,L n/W n≤A :=
    (hTime.eventually_le_const (by linarith : τ<τ+1)).mono fun n hn ↦ hn.trans (le_max_right _ _)
  let M₀ := Real.sqrt (crossoverBrownianTime (A/δ))
  have hM₀ : 0≤M₀ := Real.sqrt_nonneg _
  have hScale : ∀ᶠ n in atTop,L n*‖(c n:ℂ)‖≤M₀ := by
    filter_upwards [hAspect] with n hn
    have hc : 0≤c n := div_nonneg (Real.sqrt_nonneg _) (hL n).le
    rw [Complex.norm_real,Real.norm_of_nonneg hc]
    calc
      _ = Real.sqrt (crossoverBrownianTime ((L n/W n)/r n)) := by
        unfold c
        field_simp [(hL n).ne']
      _ ≤ M₀ := Real.sqrt_le_sqrt (by
        have hh : (L n/W n)/r n≤A/δ := div_le_div_of_nonneg_left hA hδ (ha n) |>.trans'
          (div_le_div_of_nonneg_right hn (hr n).le)
        unfold crossoverBrownianTime
        linarith only [hh])
  let K₁ := ‖T‖*K^2
  have hK₁ : 0≤K₁ := by unfold K₁; positivity
  have hWeights (n : ℕ) (hn : ∀ i,‖h n i‖≤K ∧ ‖(h n i)⁻¹‖≤K) (i : J[l n]) :
      ‖V n i‖≤K^2 ∧ ‖Q' n i‖≤K^2 := norm_crossoverPhysicalWeights_le (x n) (y n) hn i
  have hProduct₁ (n : ℕ) (hn : ∀ i,‖h n i‖≤K ∧ ‖(h n i)⁻¹‖≤K) (i : J[l n]) (p q : P) :
      ‖(Tᴴ*V n i) p q‖≤K₁ := by
    refine (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans ((norm_mul_le _ _).trans ?_)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_left (hWeights n hn i).1 (norm_nonneg _)
  have hProduct₂ (n : ℕ) (hn : ∀ i,‖h n i‖≤K ∧ ‖(h n i)⁻¹‖≤K) (i : J[l n]) (p q : P) :
      ‖(T*Q' n i) p q‖≤K₁ :=
    (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hWeights n hn i).2 (norm_nonneg _)))
  have hStrip : Tendsto (fun n ↦ HS (B n)) atTop (𝓝 0) := by
    have hLength : Tendsto L atTop atTop := tendsto_atTop_mono
      (fun j ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ))) (tendsto_natCast_atTop_atTop.comp hl)
    have hLim : Tendsto (fun n ↦ (Fintype.card P:ℝ)^2*(M₀*K₁)^2/L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hLength
    refine squeeze_zero' (.of_forall fun _ ↦ ginibreComplexFrobeniusSq_nonneg _) ?_ hLim
    filter_upwards [hTube,hScale] with n hn hsc
    have hDiag := ginibreComplexFrobeniusSq_crossoverBalancedCausalDiagonal_le T (V n) (c n)
      (hProduct₁ n hn)
    have hsc' : ‖(c n:ℂ)‖≤M₀/L n := (le_div_iff₀ (hL n)).mpr ((mul_comm _ _).trans_le hsc)
    refine hDiag.trans ?_
    change L n*(Fintype.card P:ℝ)^2*(‖(c n:ℂ)‖*K₁)^2≤_
    calc
      _ ≤ L n*(Fintype.card P:ℝ)^2*((M₀/L n)*K₁)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hsc' hK₁) 2) (by positivity)
      _ = _ := by field_simp [(hL n).ne']
  let H₀ := (Fintype.card N:ℝ)^2*(2+(K^2)^2+(M₀*K₁)^2)
  have hH₀ : 0≤H₀ := by unfold H₀; positivity
  have hIdealBounds : ∀ᶠ n in atTop,HS (D n)≤H₀ ∧ HS (D' n)≤H₀ := by
    filter_upwards [hTube,hScale] with n hn hsc
    have hKernels := ginibreComplexFrobeniusSq_crossoverBalancedKernels_le T (V n) (Q' n) (c n)
      hK₁ hM₀ hsc (hProduct₁ n hn) (hProduct₂ n hn)
    have hV (i : J[l n]) (p q : P) : ‖V n i p q‖≤K^2 :=
      (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans (hWeights n hn i).1
    have hQ (i : J[l n]) (p q : P) : ‖Q' n i p q‖≤K^2 :=
      (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans (hWeights n hn i).2
    let base := (Fintype.card N:ℝ)^2*(2+(K^2)^2)
    have hAdd : base+(Fintype.card N:ℝ)^2*(M₀*K₁)^2=H₀ := by unfold base H₀; ring
    have hCausal : HS (D n)≤base+HS (crossoverBalancedCausalKernel T (V n) (Q' n) (c n)) :=
      ginibreComplexFrobeniusSq_crossoverIdealBalancedPhysical_le _ _ _ (sq_nonneg K) hV hQ
    have hCut : HS (D' n)≤base+HS (crossoverBalancedCutKernel T (V n) (Q' n) (c n)) :=
      ginibreComplexFrobeniusSq_crossoverIdealBalancedPhysical_le _ _ _ (sq_nonneg K) hV hQ
    exact ⟨hCausal.trans ((add_le_add (le_refl base) hKernels.1).trans_eq hAdd),
      hCut.trans ((add_le_add (le_refl base) hKernels.2).trans_eq hAdd)⟩
  let J₀ := A*(((k+1:ℝ)^6*K^2*(K+K^3))^2)
  have hJ₀ : 0≤J₀ := mul_nonneg hA (sq_nonneg _)
  have hC : ∀ᶠ n in atTop,HS (C n)≤2*(1+2*J₀) := by
    filter_upwards [hTube,hGram,hAspect,hErr.eventually_le_const one_pos] with n hn hF hAsp hE
    have hY : HS (Y n)≤J₀ := by
      have h0 := ginibreComplexFrobeniusSq_ginibreRingSpatialLiftedResidual_le_of_heightFrame
        (x n) B₀ D₀ 0 (hW n) hK
        (by simpa using fun _ : J[l n] ↦ hD) (by simpa using fun _ : J[l n] ↦ hB)
        (by simpa only [ginibreRingBlockRows_amplitudeFrame,ginibreFrameSiteMass,
          Matrix.conjTranspose_conjTranspose] using fun i ↦ (hF i).1)
        (by simpa only [ginibreRingBlockRows_amplitudeFrame,ginibreFrameSiteMass,
          Matrix.conjTranspose_conjTranspose] using fun i ↦ (hF i).2.1)
        (by simpa only [ginibreRingBlockRows_amplitudeFrame,ginibreFrameSiteMass,
          Matrix.conjTranspose_conjTranspose] using fun i ↦ (hF i).2.2)
        (fun i ↦ (hFrame n hn i).1) (fun i ↦ (hFrame n hn i).2)
      dsimp only at h0
      rw [ginibreRingSpatialResidualBySite_zero] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right hAsp (sq_nonneg _))
    have hEY : HS (E n)≤2*J₀ := by
      have h0 := ginibreComplexFrobeniusSq_crossoverPhysicalGaugedResidual_sub (y n) (Y n) 0
      simp only [crossoverPhysicalGaugedResidual,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul,
        neg_zero,Matrix.fromBlocks_zero,sub_zero] at h0
      exact h0.trans_le (mul_le_mul_of_nonneg_left hY two_pos.le)
    have h0 := ginibreComplexFrobeniusSq_add_le (C n-E n) (E n)
    rw [sub_add_cancel,show C n-E n=-(E n-C n) by abel] at h0
    have hNeg : HS (-(E n-C n))=HS (E n-C n) := by
      simp only [ginibreComplexFrobeniusSq,Matrix.neg_apply,norm_neg]
    rw [hNeg] at h0
    linarith only [h0,hEY,hE]
  let S₁ := (Real.sqrt ((3/2)*δ))⁻¹
  have hS₁ : 0≤S₁ := by unfold S₁; positivity
  have hS (n : ℕ) : ‖b₀ n‖≤2 := by
    rw [show ‖b₀ n‖=Real.sqrt ((3/2)*r n) from by
      unfold b₀
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]]
    have h : (3/2:ℝ)*r n≤(2:ℝ)^2 := by linarith [hr₁ n]
    simpa only [Real.sqrt_sq (show 0≤(2:ℝ) by norm_num)] using Real.sqrt_le_sqrt h
  have hSi (n : ℕ) : ‖(b₀ n)⁻¹‖≤S₁ := by
    rw [norm_inv,show ‖b₀ n‖=Real.sqrt ((3/2)*r n) from by
      unfold b₀
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by linarith [ha n]))
  let H₁ := (Fintype.card P:ℝ)*(K+2*K)
  let H₂ := (Fintype.card P:ℝ)*(K+S₁*K)
  let H₄ := (Fintype.card N:ℝ)*2
  have hT₀ (n : ℕ) : ‖T₀ n‖≤H₄ := by
    have hEnt (i j : N) : ‖T₀ n i j‖≤2 := by
      rcases i with i|i <;> rcases j with j|j
      · simp only [T₀,Matrix.fromBlocks_apply₁₁,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
          Real.norm_of_nonneg (hr n).le]
        refine (mul_le_of_le_one_right (hr n).le ?_).trans (by linarith [hr₁ n])
        simp only [Matrix.one_apply]
        split_ifs <;> simp
      · simp [T₀]
      · simp [T₀]
      · simp only [T₀,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul,norm_mul]
        have h₂ : ‖(2/3:ℂ)‖=2/3 := by norm_num
        have hI : ‖(1:H) i j‖≤1 := by simp [Matrix.one_apply]; split_ifs <;> simp
        rw [h₂]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hS n) (by norm_num)) hI (norm_nonneg _) (by norm_num)).trans
          (by norm_num)
    apply (sq_le_sq₀ (norm_nonneg _) (by unfold H₄; positivity)).mp
    refine (sq_norm_ginibreL2Operator_le_frobenius _).trans ?_
    unfold ginibreComplexFrobeniusSq H₄
    calc
      _ ≤ ∑ _ : N,∑ _ : N,(2:ℝ)^2 := Finset.sum_le_sum fun j _ ↦
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hEnt i j) 2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  let H₃ := (Fintype.card N:ℝ)^2*K^2
  let b := H₁+H₂+H₄+K₀+2*(1+2*J₀)+H₃+H₀
  have h₁ : 0≤H₁ := by unfold H₁; positivity
  have h₂ : 0≤H₂ := by unfold H₂; positivity
  have h₃ : 0≤H₃ := by unfold H₃; positivity
  have hb : 0≤b := by unfold b; positivity
  have hBounds : ∀ᶠ n in atTop,‖P₀ n‖≤b ∧ ‖(P₀ n)⁻¹‖≤b ∧ ‖T₀ n‖≤b ∧ ‖(G n)⁻¹‖≤b ∧
      HS (C n)≤b ∧ RS (N₀ n)≤b ∧ HS (D n)≤b ∧ HS (D' n)≤b := by
    filter_upwards [hTube,hBase,hC,hIdealBounds] with n hn hg hc hI
    obtain ⟨hP,hPi⟩ := l2_norm_crossoverPhysicalBalancedFrame_and_inverse_le (x n) (y n) (hB₀ n) hK hn
    have hNormal := crossoverRectangularFrobeniusSq_crossoverPhysicalGaugedNormals_le (x n) (y n) hK hn
    have hp : ‖P₀ n‖≤H₁ := hP.trans (by unfold H₁; gcongr; exact hS n)
    have hpi : ‖(P₀ n)⁻¹‖≤H₂ := hPi.trans (by unfold H₂; gcongr; exact hSi n)
    refine ⟨hp.trans ?_,hpi.trans ?_,(hT₀ n).trans ?_,hg.2.trans ?_,hc.trans ?_,hNormal.trans ?_,hI.1.trans ?_,hI.2.trans ?_⟩
    all_goals
      change _≤b
      dsimp only [b]
      linarith only [h₁,h₂,show 0≤H₄ by unfold H₄; positivity,hK₀.le,hJ₀,h₃,hH₀]
  have hBridge := tendsto_sub_det_crossoverPhysicalCalibratedPerturbation_of_flat_limits l x y a
    W hW (fun n ↦ sub_pos.mp (hr n)) D₀ B₀ G Y
  exact hBridge b hb hBounds hErr hFreeze hResponses.1 hResponses.2 hTrace hStrip


end NHBandPoisson
