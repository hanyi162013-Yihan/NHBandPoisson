module

public import NHBandPoisson.GinibreScalarReferenceChart
public import NHBandPoisson.GinibreScalarReferenceEnergyMoments
public import NHBandPoisson.GinibreScalarReferenceTraceCoefficient
public import NHBandPoisson.GinibreScalarEnvelopeMoments
public import NHBandPoisson.GinibreWeightedAngularChartMoments

/-! The retained scalar determinant has its fixed even-power error at the
square-root scale when the decoded angular chart is supplied. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal BigOperators

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "R[" k "," l "]" => (Fin (l+1) → M[k])
local notation "U[" k "," l "]" => (Fin (l+1) → G[k])

private theorem ofReal_ginibreSqrt_pow (h : ℝ) (hh : 0≤h) (m : ℕ) :
    ENNReal.ofReal (h^m)=(ENNReal.ofReal (Real.sqrt h))^(2*m) := by
  rw [pow_mul,← ENNReal.ofReal_pow (Real.sqrt_nonneg h),Real.sq_sqrt hh,
    ENNReal.ofReal_pow hh]

set_option maxHeartbeats 14500000 in
theorem exists_lintegral_ginibreScalarReference_normalized_error
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k j : ℕ) :
    ∃ d : ℝ, 0<d ∧ ∀ {Aτ D B AHeight AWind R₀ : ℝ},
      0<Aτ → 0<D → 0≤B → 0≤AHeight → 0≤AWind → 0≤R₀ →
    ∃ W₀ : ℕ, ∃ ε₀ η : ℝ, ∃ C₀ : ℝ≥0∞,
      0<ε₀ ∧ 0<η ∧ C₀≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
      ∀ q : ℝ, 0≤q → q≤1-δ → ∀ ε : ℝ, 0<ε → ε≤ε₀ →
      ∀ τ : ℝ, 0<τ → (l+1:ℝ)/W≤η → (l+1:ℝ)*τ≤Aτ*((l+1:ℝ)/W) →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : Fin (k+1) → ℂ, (∀ i, ‖z i‖≤1) →
      ∀ ρ : ℝ, 0≤ρ → ρ≤d → (∀ i, ‖z i-a‖≤ρ) →
      (l+1:ℝ)*ρ≤R₀*Real.sqrt ((l+1:ℝ)/W) →
      ∀ b : ℝ, 0<b → ∀ v : U[k,l] → ℝ, Measurable v → ∀ ξ : U[k,l] → R[k,l], Measurable ξ →
      ∀ hξ : ∀ x i, (ξ x i).IsHermitian,
      (∀ x i, ginibreMatrixOperatorNorm (ξ x i)≤d) →
      (∀ x, (∑ i, (ginibreMatrixOperatorNorm (ξ x i))^2)≤D*ginibreTotalStepEnergy x) →
      let γ (x : U[k,l]) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hξ x i)
      Measurable γ →
      let ω := ginibreSpectralHeatBridge (k+1) τ l
      let S : Set U[k,l] := {x | ∀ i, ginibreAngularStepEnergy (x i)<b}
      let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
      (∫⁻ x, (w x)^2 ∂ω)≤ENNReal.ofReal B →
      (∀ᵐ x ∂ω.restrict S, ginibreOrderedFinProduct (γ x)=1) →
      let p := 2*(j+1)
      let h := (l+1:ℝ)/W
      eLpNorm (fun x ↦ ginibreHeatPrefixMaximum (γ x)) ((2*p:ℕ):ℝ≥0∞) (ω.restrict S)≤
        ENNReal.ofReal (AHeight*Real.sqrt h) →
      ω.restrict S {x | (∑ i, (ξ x i).trace.re)≠0}≤ENNReal.ofReal (AWind*h^p) →
      let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
      let ν := (Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube d)
      let η' := μ.prod (ν.prod (ω.withDensity w))
      ∀ a₀ : X[k,l]×R[k,l]×U[k,l] → G[k],
      (∫⁻ x : X[k,l]×R[k,l]×U[k,l], ENNReal.ofReal
        (‖ginibreRingClosedScalarNormalized a z x.1 x.2.1
          (ginibreClosedHeightReadout (a₀ x) (γ x.2.2))-1‖^p) ∂η')≤C₀*(ENNReal.ofReal h)^(j+1) := by
  obtain ⟨d,C,hd,hC,H⟩ := exists_lintegral_pow_ginibreRingClosedScalarNormalized_sub_one_le hδ k
  refine ⟨d,hd,?_⟩
  intro Aτ D B AHeight AWind R₀ hτ₀ hD hB hAH hAW hR₀
  let p := 2*(j+1)
  let m := 2*p
  let q₀ := (k+1:ℝ)*((2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2))
  let σ := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  have hq₀ : 0<q₀ := by unfold q₀; positivity
  obtain ⟨W₁,ε₁,t₁,K₁,T₁,hε₁,ht₁,hK₁,hT₁,H₁⟩ :=
    exists_lintegral_ginibreScalarReferenceEnergy_moments hδ hδ' (A:=4*(p:ℝ)*C)
      (by positivity) hD hτ₀ (sq_nonneg R₀) hB k j
  obtain ⟨W₂,ε₂,t₂,K₂,_,hε₂,ht₂,hK₂,_,H₂⟩ :=
    exists_lintegral_ginibreScalarReferenceEnergy_moments hδ hδ' (A:=0)
      le_rfl hD hτ₀ (sq_nonneg R₀) hB k (m-1)
  obtain ⟨W₃,ε₃,t₃,J₀,_,hε₃,ht₃,hJ₀,_,H₃⟩ := exists_ginibreWeightedScalarReference_frame_moments hδ hδ' k m
  obtain ⟨W₄,ε₄,t₄,_,F₀,hε₄,ht₄,_,hF₀,H₄⟩ := exists_ginibreWeightedScalarReference_frame_moments hδ hδ' k p
  obtain ⟨W₅,t₅,ht₅,H₅⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  let t := min (min t₁ t₂) (min (min t₃ t₄) (min t₅ 1))
  let ε₀ := min (min ε₁ ε₂) (min ε₃ (min ε₄ (d/(1+σ))))
  let W₆ := ⌈8*(p:ℝ)*q₀⌉₊
  let W₀ := max (max W₁ W₂) (max (max W₃ W₄) (max W₅ (max 4 W₆)))
  let S₀ := (ENNReal.ofReal B)^(1/2:ℝ)
  let U₀ := ENNReal.ofReal (q₀^m)*S₀*(2*ENNReal.ofReal ((m.factorial:ℝ)*Real.exp (2*(k+1:ℝ))))
  let T₀ := S₀*2*ENNReal.ofReal (Real.exp (2*(k+1:ℝ)*(4*(p:ℝ)*q₀)^2))
  let J₁ := S₀*J₀
  let A₁ := ENNReal.ofReal ((2:ℝ)^m)*(U₀+ENNReal.ofReal (C^m)*ENNReal.ofReal ((2:ℝ)^m)*
    (ENNReal.ofReal (R₀^m)*S₀+ENNReal.ofReal K₂))
  let T₂ := T₀^(1/2:ℝ)*(ENNReal.ofReal (Real.exp (4*(p:ℝ)*C*R₀))*ENNReal.ofReal T₁)^(1/2:ℝ)
  let B₁ := ENNReal.ofReal (C^p)*ENNReal.ofReal ((2:ℝ)^p)*
    (ENNReal.ofReal ((2:ℝ)^p)*(ENNReal.ofReal K₁+S₀*F₀)+S₀*ENNReal.ofReal (AHeight^p))
  let W₇ := S₀*ENNReal.ofReal (Real.sqrt AWind)
  have hS₀ : S₀≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hU₀ : U₀≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS₀)
    (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
  have hA₁ : A₁≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
    ⟨hU₀,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS₀,ENNReal.ofReal_ne_top⟩)⟩)
  have hT₀ : T₀≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hS₀ (by simp)) ENNReal.ofReal_ne_top
  have hT₂ : T₂≠⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hT₀)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  have hB₁ : B₁≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top hS₀ hF₀⟩),ENNReal.mul_ne_top hS₀ ENNReal.ofReal_ne_top⟩)
  obtain ⟨C₀,hC₀,H₀⟩ := H (show 0<p by unfold p; omega) J₁ A₁ T₂ B₁ W₇
    (ENNReal.mul_ne_top hS₀ hJ₀) hA₁ hT₂ hB₁ (ENNReal.mul_ne_top hS₀ ENNReal.ofReal_ne_top)
  have hσ : 0≤σ := Real.sqrt_nonneg _
  refine ⟨W₀,ε₀,t,C₀,lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (lt_min hε₄ (by positivity))),
    lt_min (lt_min ht₁ ht₂) (lt_min (lt_min ht₃ ht₄) (lt_min ht₅ zero_lt_one)),hC₀,?_⟩
  intro l W hL hWidth hW q hq hBulk ε hε hCut τ hτ hη hτh a ha z hz ρ hρ hρd hOff hρs b hb v hv ξ hξ hHerm hAng hEnergy γ hγ ω S w hw₂ hClosed _ h hHeight hWind μ ν η' a₀
  let s := Real.sqrt h
  let dρ := (l+1:ℝ)*ρ^2
  let νfull := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let ηfull := μ.prod (νfull.prod (ω.withDensity w))
  let Y (x : X[k,l]×R[k,l]×U[k,l]) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
  let sH (x : X[k,l]×R[k,l]×U[k,l]) := ginibreHeatPrefixMaximum (γ x.2.2)
  let E (x : X[k,l]×R[k,l]×U[k,l]) := ginibreRingClosedScalarClippedEnergy x.1 x.2.1 (ξ x.2.2) ρ
  let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  let c := (((k+1:ℕ):ℂ)*G₀⁻¹ (.inl 0) (.inl 0)).re
  let u (x : X[k,l]×R[k,l]×U[k,l]) := c*ginibreWishartFieldCenteredTrace x.2.1
  let θ (x : X[k,l]×R[k,l]×U[k,l]) := -(ginibreFlatAngularTraceCoefficient l (k+1) a).re*(∑ i, (ξ x.2.2 i).trace.re)
  have hη₁ : h≤t₁ := hη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη₂ : h≤t₂ := hη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη₃ : h≤t₃ := hη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη₄ : h≤t₄ := hη.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hη₅ : h≤t₅ := hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη₆ : h≤1 := hη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεa : ε≤ε₁ := hCut.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε≤ε₂ := hCut.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : ε≤ε₃ := hCut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεd : ε≤ε₄ := hCut.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεe : σ*ε≤d := by
    have h := (le_div_iff₀ (show 0<1+σ by positivity)).mp
      (hCut.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    nlinarith only [h,hε.le]
  have hw₁ : W₁≤W := ((le_max_left _ _).trans (le_max_left _ _)).trans hWidth
  have hw₂' : W₂≤W := ((le_max_right _ _).trans (le_max_left _ _)).trans hWidth
  have hw₃ : W₃≤W := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hWidth)
  have hw₄ : W₄≤W := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hWidth)
  have hw₅ : W₅≤W := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hWidth)
  have hTail : max 4 W₆≤W := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hWidth)
  have h4 : 4≤W := (le_max_left _ _).trans hTail
  have hw₆ : W₆≤W := (le_max_right _ _).trans hTail
  have hTilt : (4*(p:ℝ))*q₀≤(W:ℝ)/2 := by
    have h := (Nat.le_ceil (8*(p:ℝ)*q₀)).trans (show (W₆:ℝ)≤W by exact_mod_cast hw₆)
    linarith only [h]
  have hh : 0≤h := by unfold h; positivity
  have hs : 0≤s := Real.sqrt_nonneg _
  have hs₁ : s≤1 := (Real.sqrt_le_sqrt hη₆).trans_eq Real.sqrt_one
  have hL₁ : (1:ℝ)≤l+1 := by exact_mod_cast (Nat.succ_pos l)
  have hdρ : 0≤dρ := by unfold dρ; positivity
  have hdρ' : dρ≤R₀^2*h := by
    have hhρ := pow_le_pow_left₀ (show 0≤(l+1:ℝ)*ρ by positivity) hρs 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hh] at hhρ
    refine le_trans ?_ hhρ
    unfold dρ
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hL₁ (by norm_num)) (sq_nonneg _)
  have hr : (l+1:ℝ)*ρ≤R₀ := hρs.trans (mul_le_of_le_one_right hR₀ hs₁)
  obtain ⟨hM₁,hM₂⟩ := H₅ hL hw₅ hW hη₅ hq hBulk
  letI : IsProbabilityMeasure (ginibreFrameNormalizedTrueTangentMeasure k l W q) :=
    isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure
      (ne_of_gt ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le hM₁)) hM₂
  letI : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  letI : IsProbabilityMeasure νfull := by unfold νfull; infer_instance
  letI : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) hτ l
  have hμ : μ Set.univ≤1 := by change (Measure.restrict _ _) Set.univ≤_; rw [Measure.restrict_apply_univ]; exact prob_le_one
  have hν : ν Set.univ≤1 := by change (Measure.restrict _ _) Set.univ≤_; rw [Measure.restrict_apply_univ]; exact prob_le_one
  letI : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  have hω : ω Set.univ≤1 := by simp
  have hw : Measurable w := measurable_ginibreAngularAbsoluteLikelihood _ _
    (continuous_ginibreAngularHeatCutoff b).measurable hv
  have hMass : (ω.withDensity w) Set.univ≤S₀ := (ginibreScalarAngularAbsoluteMass_le ω hω w hw).trans
    (ENNReal.rpow_le_rpow hw₂ (by norm_num))
  letI : IsFiniteMeasure (ω.withDensity w) := ⟨hMass.trans_lt (lt_top_iff_ne_top.mpr hS₀)⟩
  have hMeasure : η'≤ηfull := Measure.prod_mono le_rfl (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hηMass : η' Set.univ≤S₀ := by
    unfold η'
    simp only [← Set.univ_prod_univ,Measure.prod_prod]
    exact (mul_le_mul' hμ (mul_le_mul' hν hMass)).trans_eq (by simp)
  let A (x : U[k,l]) := ∑ i, (ginibreMatrixOperatorNorm (ξ x i))^2
  have hA : Measurable A := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_ginibreScalarMatrixOperatorNorm (k+1)).comp ((measurable_pi_apply i).comp hξ)).pow_const 2
  have hA₀ (x : U[k,l]) : 0≤A x ∧ A x≤D*ginibreTotalStepEnergy x := ⟨by unfold A; positivity,hEnergy x⟩
  obtain ⟨hElo,hET⟩ := H₁ hL hw₁ hW hq hBulk hε hεa hτ hη₁ hτh hdρ hdρ' A hA hA₀ w hw hw₂
  have hEhi := (H₂ hL hw₂' hW hq hBulk hε hεb hτ hη₂ hτh hdρ hdρ' A hA hA₀ w hw hw₂).1
  rw [show m-1+1=m by unfold m p; omega] at hEhi
  have hEqPow : (∫⁻ x, ENNReal.ofReal ((E x)^(j+1)) ∂η')≤ENNReal.ofReal K₁*(ENNReal.ofReal s)^p := by
    refine (lintegral_mono' hMeasure le_rfl).trans (hElo.trans_eq ?_)
    rw [ENNReal.ofReal_mul hK₁.le,ofReal_ginibreSqrt_pow h hh]
  have hEqHi : (∫⁻ x, ENNReal.ofReal ((E x)^m) ∂η')≤ENNReal.ofReal K₂*(ENNReal.ofReal s)^(2*m) := by
    refine (lintegral_mono' hMeasure le_rfl).trans (hEhi.trans_eq ?_)
    rw [ENNReal.ofReal_mul hK₂.le,ofReal_ginibreSqrt_pow h hh]
  have hEqExp : (∫⁻ x, ENNReal.ofReal (Real.exp ((4*(p:ℝ)*C)*E x)) ∂η')≤ENNReal.ofReal T₁ :=
    (lintegral_mono' hMeasure le_rfl).trans hET
  have hJ := (H₃ hL hw₃ hW (q:=q) (ε:=ε) hq hBulk hε hεc hη₃
    (Y:=R[k,l]) (Z:=U[k,l]) ν ω hν hω w hw ENNReal.ofReal_ne_top hw₂).1
  have hF := (H₄ hL hw₄ hW (q:=q) (ε:=ε) hq hBulk hε hεd hη₄
    (Y:=R[k,l]) (Z:=U[k,l]) ν ω hν hω w hw ENNReal.ofReal_ne_top hw₂).2
  rw [ENNReal.ofReal_pow hs] at hJ hF
  have hc : |c|≤q₀ := (Complex.abs_re_le_norm _).trans (by
    simpa only [Nat.cast_add,Nat.cast_one] using norm_ginibreFlatRadialTraceCoefficient_le (l:=l) (k:=k+1) a hδ ha)
  obtain ⟨hU,hUexp⟩ := lintegral_ginibreWeightedScalarReference_scaled_radial_trace_moments μ ω hμ hω w hw
    ENNReal.ofReal_ne_top hw₂ (l:=l) (k:=k+1) (by omega) h4 m (a:=4*(p:ℝ)) (by positivity) hc hTilt hη₆
  simp only [Nat.cast_add,Nat.cast_one] at hU hUexp
  obtain ⟨hY,hθ⟩ := lintegral_ginibreWeightedAngularChart_height_and_winding μ ν ω hμ hν hω hb v hv γ hγ ξ hξ
    (-(ginibreFlatAngularTraceCoefficient l (k+1) a).re) p (by unfold p; omega) hh hAH hAW
    ENNReal.ofReal_ne_top hw₂ hHeight hWind
  rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg hAH _),ENNReal.ofReal_pow hs,← mul_assoc] at hY
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg AWind),ENNReal.ofReal_pow hs,← mul_assoc] at hθ
  let Ω := X[k,l]×R[k,l]×U[k,l]
  let mid (x : Ω) : R[k,l] := x.2.1
  let last (x : Ω) : U[k,l] := x.2.2
  have hMid : Measurable mid := measurable_fst.comp measurable_snd
  have hLast : Measurable last := measurable_snd.comp measurable_snd
  have hEm : Measurable E :=
    measurable_ginibreRingClosedScalarClippedEnergy (k:=k) (l:=l) (Ω:=Ω)
      Prod.fst mid (ξ ∘ last) ρ measurable_fst hMid (hξ.comp hLast)
  have hUm : Measurable u := ((measurable_ginibreWishartFieldCenteredTrace (J:=Fin (l+1)) (k:=k+1)).comp hMid).const_mul c
  have hsH : Measurable sH := (measurable_ginibreHeatPrefixMaximum (k+1) (l+1)).comp (hγ.comp hLast)
  have hGood := ae_ginibreScalarReference_chart (W:=W) (ginibreFrameNormalizedTrueTangentMeasure k l W q) ω
    hε.le hb hεe v ξ hHerm hAng hClosed a₀
  have hEn (x : X[k,l]×R[k,l]×U[k,l]) : 0≤E x := ginibreRingClosedScalarClippedEnergy_nonneg _ _ _ _
  have hUp : (∫⁻ x, ENNReal.ofReal (|u x|^m) ∂η')≤U₀*(ENNReal.ofReal s)^m :=
    (lintegral_mono' hMeasure le_rfl).trans hU
  have hUe : (∫⁻ x, ENNReal.ofReal (Real.exp ((4*(p:ℝ))*|u x|)) ∂η')≤T₀ :=
    (lintegral_mono' hMeasure le_rfl).trans hUexp
  let r := (l+1:ℝ)*ρ
  have hEnv := lintegral_pow_ginibreScalarExtensiveEnvelope_le η' u E hUm hEm hEn hC.le
    (show 0≤r by unfold r; positivity) hR₀ hs hs₁ hρs m hηMass hUp hEqHi
  have hEnvExp := lintegral_exp_ginibreScalarExtensiveEnvelope_le η' u E hUm hEm hC.le
    (show 0≤2*(p:ℝ) by positivity) hr (by simpa only [show 2*(2*(p:ℝ))=4*(p:ℝ) by ring] using hUe)
    (by simpa only [show 2*(2*(p:ℝ))=4*(p:ℝ) by ring] using hEqExp)
  rw [show 2*(2*(p:ℝ))=4*(p:ℝ) by ring] at hEnvExp
  have hBorder := lintegral_pow_ginibreScalarJacobiEnvelope_le η' E
    (fun x ↦ ginibreFrameActualPrefixDeviation x.1) sH hEm
    (measurable_ginibreFrameActualPrefixDeviation.comp measurable_fst) hsH hEn
    (fun x ↦ ginibreFrameActualPrefixDeviation_nonneg x.1) (fun _ ↦ ginibreHeatPrefixMaximum_nonneg _) hC.le (j+1)
    hEqPow hF hY
  have hResult := H₀ hL a ha z hz ρ hρ hρd hOff η' Prod.fst (fun x ↦ x.2.1) (fun x ↦ ξ x.2.2)
    Y sH measurable_fst hMid (hξ.comp hLast) hsH
    (fun _ ↦ ginibreHeatPrefixMaximum_nonneg _) (fun x i ↦ hHerm x.2.2 i) hGood
    (ENNReal.ofReal s) hJ hEnv hEnvExp hBorder hθ
  have hsPow := (ofReal_ginibreSqrt_pow h hh (j+1)).symm
  rw [ENNReal.ofReal_pow hh] at hsPow
  exact hResult.trans_eq (by rw [hsPow])

end NHBandPoisson
