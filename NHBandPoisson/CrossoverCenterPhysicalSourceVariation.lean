module

public import NHBandPoisson.CrossoverCenterPhysicalUniformDeterminant
public import NHBandPoisson.CrossoverCenterLiftedSourceLinear
public import NHBandPoisson.CrossoverPhysicalSpatialRegularBorder
public import NHBandPoisson.CrossoverPhysicalCenterBorderComparison

/-! Continuous variations of microscopic source matrices can be passed
through the actual finite physical border uniformly on the regular tube. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator Kronecker BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "HS" => ginibreComplexFrobeniusSq

theorem crossoverCenterPhysicalBorderDeterminant_eq_gaugedBorder
    (x : X[l]) (y : J[l] → U) (R : J[l] → M) (W : ℝ) (D B : M) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R y 0
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let Z := crossoverCenterLiftedSourceResidual Q D B σ
    crossoverCenterPhysicalBorderDeterminant x y R W D B =
      (((2/3:ℂ)*1)^Fintype.card P)*(1+crossoverPhysicalGaugedBorderNormalized x y G Z).det := by
  intro σ G Q Z
  let c : ℂ := Real.sqrt (3/2:ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hU := crossoverPhysicalBalancedFrame_det_isUnit (ginibreFramePhysicalPrefix x)
      (ginibreFramePhysicalPrefix_isUnit_det x) y hc
  have hZ : Z = ginibreRingResidualBySite Q ((σ:ℂ) • B) D σ*ginibreRingCutAmplitudeTransfer Q := by
    dsimp only [Z,crossoverCenterLiftedSourceResidual]
    rw [ginibreRingSpatialResidualBySite_zero]
  change (1+crossoverPhysicalCalibratedPerturbation x y G
    (ginibreRingResidualBySite Q ((σ:ℂ) • B) D σ*ginibreRingCutAmplitudeTransfer Q) 1 c).det = _
  rw [← hZ]
  exact det_one_add_crossoverCalibratedBorder 1 c hc _ hU _ _ _

set_option maxHeartbeats 7000000 in
theorem tendsto_sub_det_crossoverCenterPhysicalBorderDeterminant_moving_source
    (l : ℕ → ℕ) (hSize : ∀ n,3 ≤ l n+1)
    (x : ∀ n,X[l n]) (y : ∀ n,J[l n] → U) (R : ∀ n,J[l n] → M)
    (W : ℕ → ℝ) (hW : ∀ n,0 < W n) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D B : ℕ → M) (D₀ B₀ : M) (hD : Tendsto D atTop (𝓝 D₀)) (hB : Tendsto B atTop (𝓝 B₀))
    {K : ℝ} (hK : 0 ≤ K) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0 ≤ s n)
    (hTube : ∀ᶠ n in atTop,∀ i,‖ginibreFramePhysicalPrefix (x n) i‖≤K ∧
      ‖(ginibreFramePhysicalPrefix (x n) i)⁻¹‖≤K)
    (hSteps : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n) :
    Tendsto (fun n ↦ crossoverCenterPhysicalBorderDeterminant (x n) (y n) (R n) (W n) (D n) (B n) -
      crossoverCenterPhysicalBorderDeterminant (x n) (y n) (R n) (W n) D₀ B₀) atTop (𝓝 0) := by
  let g n := ginibrePhysicalFrameBackward (x n)
  let h n := ginibrePhysicalFrameForward (x n)
  let G n := ginibreRingGaugedAugmented (g n) (h n) (R n) (y n) 0
  let Q₀ n := ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix (x n))
  let Q n := ginibreRingFrameNormalScale (l n) • Q₀ n
  let F₀ n (i : J[l n]) := (ginibreRingBlockRows (Q₀ n) i)ᴴ * ginibreRingBlockRows (Q₀ n) i
  let L n (i : J[l n]) := ginibreRingBlockRows (Q₀ n) i ⊗ₖ (1:M)
  let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
  let Z₀ n := crossoverCenterLiftedSourceResidual (Q n) D₀ B₀ (σ n)
  let Z₁ n := crossoverCenterLiftedSourceResidual (Q n) (D n) (B n) (σ n)
  let T₀ n := crossoverPhysicalGaugedBorderNormalized (x n) (y n) (G n) (Z₀ n)
  let T₁ n := crossoverPhysicalGaugedBorderNormalized (x n) (y n) (G n) (Z₁ n)
  obtain ⟨C,hC,hBase,_⟩ := exists_crossoverCenterPhysicalBase_inverse_freeze_of_small_steps l x y R s hs hs₀ hSteps
  let U₀ := K+2*K^2+‖D₀‖+‖B₀‖+1
  let K₁ := max 1 U₀
  have hU : 1≤K₁ := le_max_left _ _
  have hU₀ : 0≤K₁ := zero_le_one.trans hU
  have hK' : K≤K₁ := (by unfold U₀; linarith [sq_nonneg K,norm_nonneg D₀,norm_nonneg B₀] : K≤U₀).trans (le_max_right _ _)
  have hK₂ : 2*K^2≤K₁ := (by unfold U₀; linarith [norm_nonneg D₀,norm_nonneg B₀] : 2*K^2≤U₀).trans (le_max_right _ _)
  have hD₀ : ‖D₀‖+1≤K₁ := (by unfold U₀; linarith [sq_nonneg K,norm_nonneg B₀] : ‖D₀‖+1≤U₀).trans (le_max_right _ _)
  have hB₀ : ‖B₀‖+1≤K₁ := (by unfold U₀; linarith [sq_nonneg K,norm_nonneg D₀] : ‖B₀‖+1≤U₀).trans (le_max_right _ _)
  have hDU : ∀ᶠ n in atTop, ‖D n‖≤K₁ :=
    (hD.norm.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)).mono fun _ h ↦ h.trans hD₀
  have hBU : ∀ᶠ n in atTop, ‖B n‖≤K₁ :=
    (hB.norm.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)).mono fun _ h ↦ h.trans hB₀
  let C₀ n (i : J[l n]) := ∑ j,ginibreRingOrdinaryWeight i j • F₀ n j
  have hPert : Tendsto (fun n ↦ (8*K^4)*s n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hs.const_mul (8*K^4)
  have hGram : ∀ᶠ n in atTop,∀ i, ‖F₀ n i‖≤K₁ ∧ IsUnit (C₀ n i).det ∧ ‖(C₀ n i)⁻¹‖≤K₁ ∧
      ‖L n i‖≤K₁ ∧ ‖(L n i)⁻¹‖≤K₁ := by
    filter_upwards [hTube,hSteps,hs.eventually_le_const (by norm_num : (0:ℝ)<1/8),
      hPert.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n hn ht hs₁ hp i
    have hi := crossoverCenterPhysical_ordinary_covariance_le (x n) (hSize n) hK (hs₀ n)
      hn (fun j ↦ (ht j).1) hs₁ hp i
    have hf₀ : F₀ n = ginibreFrameSiteMass (ginibreFramePhysicalPrefix (x n)) := by
      ext j a b
      simp only [F₀,Q₀,ginibreRingBlockRows_amplitudeFrame,Matrix.conjTranspose_conjTranspose,
        ginibreFrameSiteMass]
    have hL₀ : L n i = (ginibreFramePhysicalPrefix (x n) i)ᴴ ⊗ₖ (1:M) := by
      simp only [L,Q₀,ginibreRingBlockRows_amplitudeFrame]
    unfold C₀
    rw [hf₀,hL₀]
    refine ⟨hi.1.trans ((by linarith only [sq_nonneg K] : K^2≤2*K^2).trans hK₂),hi.2.1,hi.2.2.trans hK₂,?_,?_⟩
    · exact (l2_norm_ginibreKronecker_one_le _).trans
        (by rw [Matrix.l2_opNorm_conjTranspose]; exact (hn i).1.trans hK')
    · rw [Matrix.inv_kronecker,inv_one,← Matrix.conjTranspose_nonsing_inv]
      exact (l2_norm_ginibreKronecker_one_le _).trans
        (by rw [Matrix.l2_opNorm_conjTranspose]; exact (hn i).2.trans hK')
  let E := max 1 (τ+1)
  have hE₀ : 0≤E := zero_le_one.trans (le_max_left _ _)
  have hE : ∀ᶠ n in atTop, (l n+1:ℝ)/W n≤E :=
    (hTime.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)).mono fun _ h ↦ h.trans (le_max_right _ _)
  let H := (Fintype.card (P⊕P):ℝ)+(1+C^2)*(2*((Fintype.card P:ℝ)*K₁)^2)*(Fintype.card P:ℝ)+
    2*C^2*(E*((k+1:ℝ)^6*K₁^2*(K₁+K₁^3))^2)
  have hBoth : ∀ᶠ n in atTop,HS (T₀ n)≤H ∧ HS (T₁ n)≤H := by
    filter_upwards [hBase,hGram,hDU,hBU,hE] with n hG hF hDn hBn hEn
    have hBound (D' B' : M) (hD' : ‖D'‖≤K₁) (hB' : ‖B'‖≤K₁) :=
      ginibreComplexFrobeniusSq_crossoverPhysicalSpatialBorder_le_on_regular_chart
        (x n) (y n) (G n) B' D' 0 (hW n) hU₀ hEn hG.2
        (fun i ↦ by simpa only [Pi.zero_apply,zero_smul,sub_zero] using hD')
        (fun i ↦ by simpa only [Pi.zero_apply,zero_smul,sub_zero] using hB')
        (fun i ↦ (hF i).1) (fun i ↦ (hF i).2.1) (fun i ↦ (hF i).2.2.1)
        (fun i ↦ (hF i).2.2.2.1) (fun i ↦ (hF i).2.2.2.2)
    exact ⟨hBound D₀ B₀ ((le_add_of_nonneg_right zero_le_one).trans hD₀)
      ((le_add_of_nonneg_right zero_le_one).trans hB₀),hBound (D n) (B n) hDn hBn⟩
  let K' := E*((k+1:ℝ)^6*K₁^2*(K₁+K₁^3))^2
  let e n := max ‖D n-D₀‖ ‖B n-B₀‖
  have he : Tendsto e atTop (𝓝 0) := by
    have hD' : Tendsto (fun _ : ℕ ↦ D₀) atTop (𝓝 D₀) := tendsto_const_nhds
    have hB' : Tendsto (fun _ : ℕ ↦ B₀) atTop (𝓝 B₀) := tendsto_const_nhds
    simpa only [e,sub_self,norm_zero,max_self] using (hD.sub hD').norm.max (hB.sub hB').norm
  have hZ : ∀ᶠ n in atTop, HS (Z₁ n-Z₀ n) ≤ K'*(e n)^2 := by
    filter_upwards [hGram,hE] with n hf he₀
    rw [show Z₁ n-Z₀ n = crossoverCenterLiftedSourceResidual (Q n) (D n-D₀) (B n-B₀) (σ n)
      from (crossoverCenterLiftedSourceResidual_sub (Q n) (D n) D₀ (B n) B₀ (σ n)).symm]
    refine (ginibreComplexFrobeniusSq_crossoverCenterLiftedSourceResidual_le_source_norm
      (x n) (D n-D₀) (B n-B₀) (hW n) hU (fun i ↦ (hf i).1) (fun i ↦ (hf i).2.1)
      (fun i ↦ (hf i).2.2.1) (fun i ↦ (hf i).2.2.2.1) (fun i ↦ (hf i).2.2.2.2)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he₀ (sq_nonneg _)) (sq_nonneg _)
  have hRate : Tendsto (fun n ↦ Real.exp (2*(H+H)+1)*Real.sqrt (C^2*(2*(K'*(e n)^2))))
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((((he.pow 2).const_mul K').const_mul 2).const_mul (C^2))).const_mul (Real.exp (2*(H+H)+1))
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,Real.sqrt_zero,Function.comp_def] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hRate
  filter_upwards [hBase,hBoth,hZ] with n hg hb hz
  rw [crossoverCenterPhysicalBorderDeterminant_eq_gaugedBorder,
    crossoverCenterPhysicalBorderDeterminant_eq_gaugedBorder,← mul_sub,norm_mul]
  have hCoeff : ‖((2/3:ℂ)*1)^Fintype.card P‖≤1 := by norm_num [norm_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
  refine (mul_le_of_le_one_left (norm_nonneg _) hCoeff).trans ?_
  refine (norm_det_crossoverPhysicalGaugedBorderNormalized_sub_le_at_zero (x n) (y n)
    (g n) (h n) (R n) (Z₀ n) (Z₁ n) hg.1).trans ?_
  change Real.exp (2*(HS (T₀ n)+HS (T₁ n))+1)*Real.sqrt (‖(G n)⁻¹‖^2*(2*HS (Z₁ n-Z₀ n))) ≤ _
  apply mul_le_mul
  · exact Real.exp_le_exp.mpr (by linarith only [hb.1,hb.2])
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg.2 2)
      (mul_le_mul_of_nonneg_left hz (by positivity))
      (mul_nonneg (by norm_num) (ginibreComplexFrobeniusSq_nonneg _)) (sq_nonneg _)
  · exact Real.sqrt_nonneg _
  · exact Real.exp_nonneg _

set_option maxHeartbeats 3400000 in
theorem eventually_crossoverCenterPhysicalBorderDeterminant_moving_source
    (l : ℕ → ℕ) (hSize : ∀ n,3 ≤ l n+1)
    (W : ℕ → ℝ) (hW : ∀ n,0 < W n) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (D B : ℕ → M) (D₀ B₀ : M) (hD : Tendsto D atTop (𝓝 D₀)) (hB : Tendsto B atTop (𝓝 B₀))
    {K : ℝ} (hK : 0 ≤ K) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0 ≤ s n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (x : X[l n]) (y : J[l n] → U) (R : J[l n] → M),
      (∀ i,‖ginibreFramePhysicalPrefix x i‖ ≤ K ∧ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖ ≤ K) →
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ s n ∧
        ‖R i-1‖ ≤ s n ∧ ‖(y (finRotate (l n+1) i)).val-(y i).val‖ ≤ s n) →
      ‖crossoverCenterPhysicalBorderDeterminant x y R (W n) (D n) (B n) -
        crossoverCenterPhysicalBorderDeterminant x y R (W n) D₀ B₀‖ < ε := by
  by_contra h
  have hf := not_eventually.mp h
  push Not at hf
  obtain ⟨m,hm,hw⟩ := extraction_of_frequently_atTop hf
  choose x y R hFrame hSteps hFar using hw
  have h := tendsto_sub_det_crossoverCenterPhysicalBorderDeterminant_moving_source
    (l ∘ m) (fun n ↦ hSize (m n)) x y R (W ∘ m) (fun n ↦ hW (m n))
    (hTime.comp hm.tendsto_atTop) (D ∘ m) (B ∘ m) D₀ B₀
    (hD.comp hm.tendsto_atTop) (hB.comp hm.tendsto_atTop) hK
    (s ∘ m) (hs.comp hm.tendsto_atTop) (fun n ↦ hs₀ (m n)) (.of_forall hFrame) (.of_forall hSteps)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp h ε hε).exists
  exact (not_lt_of_ge (hFar n)) (by simpa only [Function.comp_apply,dist_zero_right] using hn)

end NHBandPoisson
