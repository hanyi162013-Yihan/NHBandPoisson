module

public import NHBandPoisson.GinibreScalarReferenceError
public import NHBandPoisson.GinibreDeterminantPhaseMoments

/-! All fixed moments of the normalized extensive determinant under
the same retained reference law used for the scalar and positive
grades. Only the modulus is needed here. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "R[" k "," l "]" => (Fin (l+1) → M[k])
local notation "U[" k "," l "]" => (Fin (l+1) → G[k])

set_option maxHeartbeats 13000000 in
theorem exists_ginibreRetainedExtensive_envelope
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ d : ℝ, 0<d ∧ ∀ {Aτ D B R₀ : ℝ},
      0<Aτ → 0<D → 0≤B → 0≤R₀ →
      ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C₀ : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C₀≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
      ∀ {q ε τ : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → 0<τ → (l+1:ℝ)/W≤η →
      (l+1:ℝ)*τ≤Aτ*((l+1:ℝ)/W) →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : Fin (k+1) → ℂ, (∀ i, ‖z i‖≤1) →
      ∀ {ρ : ℝ}, 0≤ρ → ρ≤d → (∀ i, ‖z i-a‖≤ρ) →
      (l+1:ℝ)*ρ≤R₀*Real.sqrt ((l+1:ℝ)/W) →
      ∀ {b : ℝ}, 0<b → ∀ v : U[k,l] → ℝ, Measurable v →
      ∀ ξ : U[k,l] → R[k,l], Measurable ξ → ∀ hξ : ∀ y i, (ξ y i).IsHermitian,
      (∀ y i, ginibreMatrixOperatorNorm (ξ y i)≤d) →
      (∀ y, (∑ i, (ginibreMatrixOperatorNorm (ξ y i))^2)≤D*ginibreTotalStepEnergy y) →
      let γ (y : U[k,l]) (i : Fin (l+1)) := ginibreHermitianExponential (ξ y i) (hξ y i)
      let ω := ginibreSpectralHeatBridge (k+1) τ l
      let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
      (∫⁻ y, (w y)^2 ∂ω)≤ENNReal.ofReal B →
      (∀ᵐ y ∂ω.restrict {y | ∀ i, ginibreAngularStepEnergy (y i)<b}, ginibreOrderedFinProduct (γ y)=1) →
      let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
      let ν := (Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube d)
      let m := μ.prod (ν.prod (ω.withDensity w))
      ∀ a₀ : X[k,l]×R[k,l]×U[k,l] → G[k],
      let Y (x : X[k,l]×R[k,l]×U[k,l]) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
      let E₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let E₁ (x : X[k,l]×R[k,l]×U[k,l]) :=
        ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x.1) (ginibrePhysicalFrameForward x.1)
          (fun i ↦ x.2.1 i-ginibreRingRadialShift z (Y x) i) (Y x) a
      ∃ g : X[k,l]×R[k,l]×U[k,l] → ℝ, Measurable g ∧ (∀ x, 0≤g x) ∧
        (∀ᵐ x ∂m, ‖(E₁ x).det/E₀.det‖≤g x) ∧ (∫⁻ x, ENNReal.ofReal ((g x)^p) ∂m)≤C₀ := by
  obtain ⟨d₀,C,_,hd₀,hC,_,Hchart⟩ := exists_ginibreRingClosedScalar_chart hδ k
  let d := min d₀ 1
  have hd : 0<d := lt_min hd₀ zero_lt_one
  have hd₁ : d≤d₀ := min_le_left _ _
  have hd₂ : d≤1 := min_le_right _ _
  refine ⟨d,hd,?_⟩
  intro Aτ D B R₀ haτ hD hB hR₀
  let A := (p:ℝ)
  let q₀ := (k+1:ℝ)*((2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2))
  let σ := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  let W₃ := ⌈4*A*q₀⌉₊
  obtain ⟨W₁,ε₁,η₁,_,T₁,hε₁,hη₁,_,_,HE⟩ :=
    exists_lintegral_ginibreScalarReferenceEnergy_moments hδ hδ' (A:=2*A*C)
      (by unfold A; positivity) hD haτ (sq_nonneg R₀) hB k 0
  obtain ⟨W₂,η₂,hη₂,HM⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  let U₀ := (ENNReal.ofReal B)^(1/2:ℝ)*2*ENNReal.ofReal (Real.exp (2*(k+1:ℝ)*(2*A*q₀)^2))
  let C₀ := U₀^(1/2:ℝ)*(ENNReal.ofReal (Real.exp (2*A*C*R₀))*ENNReal.ofReal T₁)^(1/2:ℝ)
  have hU₀ : U₀≠⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (by simp)) ENNReal.ofReal_ne_top
  have hC₀ : C₀≠⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hU₀)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  refine ⟨max W₁ (max W₂ (max W₃ 4)),min ε₁ (d/(1+σ)),min η₁ (min η₂ 1),C₀,
    lt_min hε₁ (by positivity),lt_min hη₁ (lt_min hη₂ zero_lt_one),hC₀,?_⟩
  intro l W hL hW₀ hW q ε τ hq hBulk hε hCut hτ hh hτh a ha z hz ρ hρ hρd hOff hρs b hb v hv ξ hξ
    hHerm hAng hAngular γ ω w hw₂ hClosed μ ν m a₀ Y E₀ E₁
  let Ω := X[k,l]×R[k,l]×U[k,l]
  let νfull := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let mfull := μ.prod (νfull.prod (ω.withDensity w))
  let s := Real.sqrt ((l+1:ℝ)/W)
  let r := (l+1:ℝ)*ρ
  let H (y : U[k,l]) := ∑ i, (ginibreMatrixOperatorNorm (ξ y i))^2
  let Q (x : Ω) := ginibreRingClosedScalarClippedEnergy x.1 x.2.1 (ξ x.2.2) ρ
  let T₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  let c := (((k+1:ℕ):ℂ)*T₀⁻¹ (.inl 0) (.inl 0)).re
  let u (x : Ω) := c*ginibreWishartFieldCenteredTrace x.2.1
  let θ (x : Ω) := -(ginibreFlatAngularTraceCoefficient l (k+1) a).re*(∑ i, (ξ x.2.2 i).trace.re)
  have hW₁ := (le_max_left W₁ (max W₂ (max W₃ 4))).trans hW₀
  have hW₂ := ((le_max_left W₂ _).trans (le_max_right W₁ _)).trans hW₀
  have hW₃ := (((le_max_left W₃ 4).trans (le_max_right W₂ _)).trans (le_max_right W₁ _)).trans hW₀
  have hW₄ := (((le_max_right W₃ 4).trans (le_max_right W₂ _)).trans (le_max_right W₁ _)).trans hW₀
  have hh₁ : (l+1:ℝ)/W≤η₁ := hh.trans (min_le_left _ _)
  have hh₂ : (l+1:ℝ)/W≤η₂ := (hh.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hh₃ : (l+1:ℝ)/W≤1 := (hh.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hs₁ : s≤1 := Real.sqrt_le_one.mpr hh₃
  have hr : r≤R₀ := hρs.trans (mul_le_of_le_one_right hR₀ hs₁)
  have hρ₂ : (l+1:ℝ)*ρ^2≤R₀^2*((l+1:ℝ)/W) := by
    have hp := pow_le_pow_left₀ (by unfold r; positivity : 0≤r) hρs 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hp
    refine le_trans ?_ hp
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg l) : 1≤(l+1:ℝ)) (by norm_num))
      (sq_nonneg ρ)
  have hCut₂ : σ*ε≤d := by
    have h := (le_div_iff₀ (show 0<1+σ by positivity)).mp (hCut.trans (min_le_right _ _))
    linarith only [h,hε.le,mul_add ε 1 σ, mul_comm ε σ]
  obtain ⟨hM₁,hM₂⟩ := HM hL hW₂ hW hh₂ hq hBulk
  let _ : IsProbabilityMeasure (ginibreFrameNormalizedTrueTangentMeasure k l W q) :=
    isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure
      (ne_of_gt ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le hM₁)) hM₂
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let _ : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) hτ l
  have hμ : μ Set.univ≤1 := by change (Measure.restrict _ _) Set.univ≤_; rw [Measure.restrict_apply_univ]; exact prob_le_one
  have hω : ω Set.univ≤1 := by simp
  have hw : Measurable w := measurable_ginibreAngularAbsoluteLikelihood _ _
    (continuous_ginibreAngularHeatCutoff b).measurable hv
  have hMass : (ω.withDensity w) Set.univ≤(ENNReal.ofReal B)^(1/2:ℝ) :=
    (ginibreScalarAngularAbsoluteMass_le ω hω w hw).trans (ENNReal.rpow_le_rpow hw₂ (by norm_num))
  let _ : IsFiniteMeasure (ω.withDensity w) := ⟨hMass.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))⟩
  have hMeasure : m≤mfull := Measure.prod_mono le_rfl (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hH : Measurable H := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_ginibreScalarMatrixOperatorNorm (k+1)).comp ((measurable_pi_apply i).comp hξ)).pow_const 2
  have hH₀ (x : U[k,l]) : 0≤H x ∧ H x≤D*ginibreTotalStepEnergy x := ⟨by unfold H; positivity,hAngular x⟩
  have hQ := (HE hL hW₁ hW hq hBulk hε (hCut.trans (min_le_left _ _)) hτ hh₁ hτh
    (by positivity : 0≤(l+1:ℝ)*ρ^2) hρ₂ H hH hH₀ w hw hw₂).2
  have hQE : (∫⁻ x, ENNReal.ofReal (Real.exp ((2*A*C)*Q x)) ∂m)≤ENNReal.ofReal T₁ :=
    (lintegral_mono' hMeasure le_rfl).trans hQ
  have hTilt : (2*A)*q₀≤(W:ℝ)/2 := by
    have h := (Nat.le_ceil (4*A*q₀)).trans (show (W₃:ℝ)≤W by exact_mod_cast hW₃)
    linarith only [h]
  have hc : |c|≤q₀ := (Complex.abs_re_le_norm _).trans (by
    simpa only [Nat.cast_add,Nat.cast_one] using norm_ginibreFlatRadialTraceCoefficient_le (l:=l) (k:=k+1) a hδ ha)
  have hU := (lintegral_ginibreWeightedScalarReference_scaled_radial_trace_moments μ ω hμ hω w hw
    ENNReal.ofReal_ne_top hw₂ (l:=l) (k:=k+1) (by omega) hW₄ 0 (a:=2*A) (by unfold A; positivity) hc hTilt hh₃).2
  have hUE : (∫⁻ x, ENNReal.ofReal (Real.exp ((2*A)*|u x|)) ∂m)≤U₀ :=
    (lintegral_mono' hMeasure le_rfl).trans (by simpa only [U₀,Nat.cast_add,Nat.cast_one] using hU)
  have hMid : Measurable (fun x : Ω ↦ x.2.1) := measurable_fst.comp measurable_snd
  have hu : Measurable u := (measurable_ginibreWishartFieldCenteredTrace.comp hMid).const_mul _
  have hQM : Measurable Q := measurable_ginibreRingClosedScalarClippedEnergy _ _ _ _ measurable_fst hMid
    (hξ.comp (measurable_snd.comp measurable_snd))
  have hGood := ae_ginibreScalarReference_chart (W:=W) (ginibreFrameNormalizedTrueTangentMeasure k l W q) ω
    hε.le hb hCut₂ v ξ hHerm hAng hClosed a₀
  have hE₀ : E₀.det≠0 :=
    ((isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=k+1) a hδ ha).1).ne_zero
  have hPhase : ∀ᵐ x ∂m, ∃ e : ℂ, ‖e‖≤C*(r+Q x) ∧
      (E₁ x).det/E₀.det=Complex.exp ((u x:ℂ)+Complex.I*(θ x:ℂ)+e) := by
    filter_upwards [hGood] with x hx
    have hSmall (i : Fin (l+1)) : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x.1 i)≤d₀ ∧
        ‖x.2.1 i-1‖≤d₀ ∧ ginibreMatrixOperatorNorm (ξ x.2.2 i)≤d₀ :=
      ⟨(hx.2.2.1 i).1.trans hd₁,(hx.2.2.1 i).2.1.trans hd₁,(hx.2.2.1 i).2.2.trans hd₁⟩
    obtain ⟨_,_,_,e,he,hErr⟩ := Hchart l hL a ha z hz ρ hρ (hρd.trans hd₁) hOff x.1 x.2.1 (ξ x.2.2)
      (Y x) hx.1 (hHerm x.2.2) hx.2.1 hSmall
    have hQeq : ginibreRingClosedScalarEnergy x.1 x.2.1 (ξ x.2.2) ρ=Q x :=
      (ginibreRingClosedScalarClippedEnergy_eq _ _ _ _ (fun i ↦ (hx.2.2.1 i).2.1.trans hd₂)).symm
    refine ⟨e,?_,?_⟩
    · rw [← hQeq]
      exact hErr
    · rw [he,mul_comm,mul_div_cancel_right₀ _ hE₀]
  let g (x : Ω) := Real.exp (|u x|+C*(r+Q x))
  have hg : Measurable g := Real.continuous_exp.measurable.comp
    ((continuous_abs.measurable.comp hu).add ((hQM.const_add r).const_mul C))
  refine ⟨g,hg,fun x ↦ Real.exp_nonneg _,?_,?_⟩
  · filter_upwards [hPhase] with x ⟨e,he,hx⟩
    rw [hx]
    exact ginibre_norm_exp_of_radial_phase_error_le _ _ _ he
  · simp_rw [g,← Real.exp_nat_mul]
    exact lintegral_exp_ginibreScalarExtensiveEnvelope_le m u Q hu hQM hC.le
      (Nat.cast_nonneg p) hr hUE hQE

end NHBandPoisson
