module

public import NHBandPoisson.CrossoverCanonicalSchurEnergyTail
public import NHBandPoisson.CrossoverCriticalFrameEnvelopeMoments
public import NHBandPoisson.CrossoverCriticalRadialEnvelopeMoments
public import NHBandPoisson.CrossoverCriticalAngularEnergy
public import NHBandPoisson.CrossoverExtensivePhysicalEnvelope
public import NHBandPoisson.GinibreScalarReferenceChart
public import NHBandPoisson.GinibreScalarReferenceMarginals

/-! The normalized canonical Schur tail is integrable on the retained
positive-frame, Wishart and angular heat-bridge reference at critical
aspect ratio. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "G[" k "]" => ComplexUnitary (F[k])
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "Y[" k "," l "]" => (J[l]→G[k])

set_option maxHeartbeats 10000000 in
theorem exists_lintegral_retained_ginibreCanonicalSchurEnergyTail_pow_le
    (k p₀ : ℕ) {δ D aₜ bₜ Cₐ B R₀ R₁ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D)
    (haₜ : 0<aₜ) (hbₜ : aₜ≤bₜ) (hCₐ : 0≤Cₐ) (hB : 0≤B)
    (hR₀ : 0≤R₀) (hR₁ : 0≤R₁) {m : ℝ≥0∞} (hm : m≠0) :
    ∃ b W₀ : ℕ, 0<b ∧ ∃ d ε₀ t₀ : ℝ, 0<d ∧ 0<ε₀ ∧ 0<t₀ ∧ ∃ C : ℝ≥0∞, C≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → b≤l+1 → W₀≤W → 0<W → (l+1:ℝ)/W≤D →
      ∀ {q ε t : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ →
      m≤ginibreFrameTrueTangentMeasure k l W q Set.univ →
      0<t → t≤t₀ → aₜ≤(l+1:ℝ)*t → (l+1:ℝ)*t≤bₜ →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k]→ℂ, (∀ i, ‖z i‖≤1) →
      ∀ ρ : ℝ, 0≤ρ → ρ≤d → (∀ i, ‖z i-a‖≤ρ) → (l+1:ℝ)*ρ≤R₁ →
      ∀ (Z : M[k]) (σ : ℝ), σ^2=((l+1:ℝ)*W)⁻¹ → ginibreHilbertSchmidtSq Z≤R₀ →
        Matrix.diagonal z=a • (1:M[k])+(σ:ℂ) • Z →
      ∀ {bAngle : ℝ}, 0<bAngle → ∀ v : Y[k,l]→ℝ, Measurable v →
      ∀ ξ : Y[k,l]→S[k,l], Measurable ξ →
      ∀ hξ : ∀ y i, (ξ y i).IsHermitian,
      (∀ y i, ginibreMatrixOperatorNorm (ξ y i)≤d) →
      (∀ y, (∑ i, (ginibreMatrixOperatorNorm (ξ y i))^2)≤Cₐ*ginibreTotalStepEnergy y) →
      let γ (y : Y[k,l]) (i : J[l]) := ginibreHermitianExponential (ξ y i) (hξ y i)
      let ω := ginibreSpectralHeatBridge (k+1) t l
      let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff bAngle) v
      (∫⁻ y, (w y)^2 ∂ω)≤ENNReal.ofReal B →
      (∀ᵐ y ∂ω.restrict {y | ∀ i, ginibreAngularStepEnergy (y i)<bAngle},
        ginibreOrderedFinProduct (γ y)=1) →
      let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube d)
      let P := μ.prod (ν.prod (ω.withDensity w))
      ∀ a₀ : X[k,l]×S[k,l]×Y[k,l]→G[k],
      let Y (x : X[k,l]×S[k,l]×Y[k,l]) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
      ∀ r : ℝ,
      (∫⁻ x, (ginibreCanonicalSchurEnergyTail a z (W:ℝ) r x.1 x.2.1 (Y x))^p₀ ∂P)≤
        ENNReal.ofReal (Real.exp ((p₀:ℝ)*(-r/4)))*C := by
  obtain ⟨τ,hτ,Hframe⟩ :=
    exists_lintegral_ginibrePhysicalSchurFrameEnvelope_le_of_ratio_le hδ hδ' hD k hm
  obtain ⟨b,hb,d₁,K,K₄,hd₁,hK,hK₄,Htail⟩ :=
    exists_ginibreCanonicalSchurEnergyTail_le k hδ hδ' zero_le_one hτ.le hR₀ hD
  obtain ⟨d₂,E,A,hd₂,hE,hA,Hdet⟩ := exists_norm_ginibreRingGaugedAugmented_ratio_le_energy hδ k
  let Kₐ := ginibreRingScalarAngularConstant (k+1)
  have hKₐ : 0≤Kₐ := ginibreRingScalarAngularConstant_nonneg _
  let d := min (1/160) (min d₂ (d₁/(9+Kₐ)))
  have hd : 0<d := lt_min (by norm_num) (lt_min hd₂ (by positivity))
  have hd₁₆₀ : d≤1/160 := min_le_left _ _
  have hd₂' : d≤d₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hScale : (9+Kₐ)*d≤d₁ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0<9+Kₐ)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hd₁' : d≤d₁ := by nlinarith only [hScale,hd.le,mul_nonneg hKₐ hd.le]
  obtain ⟨ε₁,F₀,hε₁,hF₀,HF⟩ := Hframe p₀ (mul_nonneg (Nat.cast_nonneg _) hK)
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hK₄ hE.le))
  obtain ⟨W₀,S₀,hS₀,HS⟩ := exists_lintegral_ginibreWishart_radial_envelope_le (D:=D)
    (k+1) (Nat.succ_pos k) (mul_nonneg (Nat.cast_nonneg p₀) hA)
      (mul_nonneg (Nat.cast_nonneg p₀) hE.le)
  obtain ⟨t₀,Y₀,ht₀,hY₀,HY⟩ := exists_ginibreSpectralHeatBridge_total_energy_fixed_exp_le
    (k+1) (Nat.succ_pos k) haₜ hbₜ (A:=2*((p₀:ℝ)*(E*Cₐ))) (by positivity)
  let s := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  let ε₀ := min 1 (min ε₁ (d/(1+s)))
  let A₀ := (ENNReal.ofReal Y₀)^(1/2:ℝ)*(ENNReal.ofReal B)^(1/2:ℝ)
  let C := ENNReal.ofReal (Real.exp ((p₀:ℝ)*(K+R₀/8+E*(2*R₁+D))))*(F₀*(S₀*A₀))
  have hA₀ : A₀≠⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hC : C≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hF₀ (ENNReal.mul_ne_top hS₀ hA₀))
  refine ⟨b,W₀,hb,d,ε₀,t₀,hd,lt_min zero_lt_one (lt_min hε₁ (by positivity)),ht₀,C,hC,?_⟩
  intro l W hL hbL hW₀ hW hRatio q ε t hq hBulk hε hCut hMass ht hTcut hTlo hThi
    a ha z hz ρ hρ hρd hOff hρL Z σ hσ hZ hDiag bAngle hbAngle v hv ξ hmξ hξ hAngle hAngEn
    γ ω w hw hClosure μ ν P a₀ Y r
  let Ω := X[k,l]×S[k,l]×Y[k,l]
  have hεOne : ε≤1 := hCut.trans (min_le_left _ _)
  have hεF : ε≤ε₁ := hCut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεchart : s*ε≤d := by
    have h := (le_div_iff₀ (show 0<1+s by positivity)).mp
      (hCut.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [h,hε.le]
  let f (x : X[k,l]) := ENNReal.ofReal (ginibrePhysicalSchurFrameEnvelope x*Real.exp
    (K*(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)+(K₄+E)*(W:ℝ)*
      ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
  let g (x : S[k,l]) := ENNReal.ofReal (Real.exp (A*|ginibreWishartFieldCenteredTrace x|+
    E*ginibreWishartFieldClippedOperatorEnergy x))
  let h (x : Y[k,l]) := ENNReal.ofReal (Real.exp ((E*Cₐ)*ginibreTotalStepEnergy x))
  let α := ENNReal.ofReal (Real.exp (K+R₀/8-r/4+E*(2*R₁+D)))
  have hj : Measurable (fun x : X[k,l] ↦ (ginibreFrameTangentGreedyIntervalCount τ x:ℝ)) :=
    (measurable_of_countable (fun i : ℕ ↦ (i:ℝ))).comp (measurable_ginibreFrameTangentGreedyIntervalCount τ)
  have hX₄ := measurable_ginibreFrameFieldQuartic.comp
    (measurable_ginibreFrameClosedTangentField (k:=k) (n:=l))
  have hf : Measurable f := ((measurable_ginibrePhysicalSchurFrameEnvelope k l).mul
    (Real.measurable_exp.comp ((hj.const_mul K).add (hX₄.const_mul ((K₄+E)*(W:ℝ)))))).ennreal_ofReal
  have hg : Measurable g := (Real.measurable_exp.comp
    (((continuous_abs.measurable.comp measurable_ginibreWishartFieldCenteredTrace).const_mul A).add
      (measurable_ginibreWishartFieldClippedOperatorEnergy.const_mul E))).ennreal_ofReal
  have hh : Measurable h := ((measurable_ginibreTotalStepEnergy (k+1) (l+1)).const_mul (E*Cₐ)).exp.ennreal_ofReal
  have hF : (∫⁻ x, (f x)^p₀ ∂μ)≤F₀ := by
    refine (lintegral_congr (fun x ↦ ?_)).trans_le (HF hL hW hq hBulk hε hεF hRatio hMass)
    unfold f
    have hx : 0≤ginibrePhysicalSchurFrameEnvelope x := by
      unfold ginibrePhysicalSchurFrameEnvelope
      positivity
    rw [← ENNReal.ofReal_pow (mul_nonneg hx (Real.exp_nonneg _)),mul_pow,← Real.exp_nat_mul]
    congr 3
    ring
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let _ : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) ht l
  have hS : (∫⁻ x, (g x)^p₀ ∂ν)≤S₀ := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    refine (lintegral_congr (fun x ↦ ?_)).trans_le
      (HS hW₀ hW (by simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hRatio))
    unfold g
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    congr 2
    ring
  have hwM : Measurable w := measurable_ginibreAngularAbsoluteLikelihood _ _
    (continuous_ginibreAngularHeatCutoff bAngle).measurable hv
  have hwMass := (ginibreScalarAngularAbsoluteMass_le ω (by simp) w hwM).trans
    (ENNReal.rpow_le_rpow hw (by norm_num))
  let _ : IsFiniteMeasure (ω.withDensity w) := ⟨hwMass.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))⟩
  have hy₂ : (∫⁻ x, ((h x)^p₀)^2 ∂ω)≤ENNReal.ofReal Y₀ := by
    refine (lintegral_congr (fun x ↦ ?_)).trans_le (HY ht hTcut l (by omega) hTlo hThi)
    unfold h
    rw [← pow_mul,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hhp : Measurable (fun x ↦ (h x)^p₀) := hh.pow_const p₀
  have hY : (∫⁻ x,(h x)^p₀ ∂ω.withDensity w)≤A₀ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hwM hhp]
    simp_rw [Pi.mul_apply,mul_comm (w _)]
    exact (ginibreLIntegral_mul_le_sq ω hhp.aemeasurable hwM.aemeasurable).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hy₂ (by norm_num)) (ENNReal.rpow_le_rpow hw (by norm_num)))
  have hChart := ae_ginibreScalarReference_chart (W:=W) (ginibreFrameNormalizedTrueTangentMeasure k l W q) ω
    hε.le hbAngle hεchart v ξ hξ hAngle hClosure a₀
  have hClip : ∀ᵐ x : Ω ∂P, x.1∈ginibreFrameClippingBox ε :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_ginibreFrameClippingBox _))
  have hPt : ∀ᵐ x : Ω ∂P, ginibreCanonicalSchurEnergyTail a z (W:ℝ) r x.1 x.2.1 (Y x)≤
      α*(f x.1*(g x.2.1*h x.2.2)) := by
    filter_upwards [hChart,hClip] with x hx hclip
    obtain ⟨hHerm,hClosed,hSmall,_⟩ := hx
    have hSmall₀ (i : J[l]) : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x.1 i)≤1/160 :=
      (hSmall i).1.trans hd₁₆₀
    have hFields (i : J[l]) : ‖ginibrePhysicalFrameBackward x.1 i-1‖≤d₁ ∧
        ‖ginibrePhysicalFrameForward x.1 i-1‖≤d₁ ∧ ‖x.2.1 i-1‖≤d₁ := by
      obtain ⟨hg₀,hh₀⟩ := ginibreRingClosedFrame_local_size x.1 (fun j ↦ (hSmall₀ j).trans (by norm_num)) i
      have h8 : 8*d≤d₁ := by nlinarith only [hScale,hd.le,mul_nonneg hKₐ hd.le]
      have h4 : 4*d≤d₁ := by linarith only [h8,hd.le]
      refine ⟨hg₀.trans ?_,hh₀.trans ?_,(hSmall i).2.1.trans hd₁'⟩
      · exact (mul_le_mul_of_nonneg_left (hSmall ((finRotate (l+1)).symm i)).1
          (by norm_num)).trans h8
      · exact (mul_le_mul_of_nonneg_left (hSmall i).1 (by norm_num)).trans h4
    have hY₁ (i : J[l]) : ‖((Y x i)⁻¹*Y x (finRotate (l+1) i)).val-1‖≤d₁ := by
      have hz := norm_ginibreRingAngularAdjacent_sub_one_le (Nat.succ_pos k) (Y x) (ξ x.2.2)
        (hξ x.2.2) hClosed i ((hSmall i).2.2.trans (hd₁₆₀.trans (by norm_num)))
      exact hz.trans ((mul_le_mul_of_nonneg_left (hSmall i).2.2 hKₐ).trans (by nlinarith only [hScale,hd.le]))
    have hW' : 0<(W:ℝ) := by exact_mod_cast hW
    let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x.1) (ginibrePhysicalFrameForward x.1)
      (fun i ↦ x.2.1 i-ginibreRingRadialShift z (Y x) i) (Y x) a
    let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let j := (ginibreFrameTangentGreedyIntervalCount τ x.1:ℝ)
    let Q := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x.1)
    let E₀ := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x.1)
    let E₁ := ginibreWishartFieldClippedOperatorEnergy x.2.1
    let E₂ := ginibreTotalStepEnergy x.2.2
    let E₃ := |ginibreWishartFieldCenteredTrace x.2.1|
    let F := ginibrePhysicalSchurFrameEnvelope x.1
    have hFnon : 0≤F := by unfold F ginibrePhysicalSchurFrameEnvelope; positivity
    have hBound := Htail hL hbL x.1 (fun i j ↦ (hclip i j).trans hεOne) hSmall₀ a ha z
      (fun i ↦ ⟨hz i,(hOff i).trans (hρd.trans hd₁')⟩) x.2.1 (Y x) hFields hY₁
      Z σ W hW' hRatio hσ hZ hDiag r
    have hDdet := Hdet hL a ha z hz ρ hρ (hρd.trans hd₂') hOff x.1 x.2.1 (ξ x.2.2) (Y x)
      hHerm (hξ x.2.2) hClosed (fun i ↦ ⟨(hSmall i).1.trans hd₂',(hSmall i).2.1.trans hd₂',
        (hSmall i).2.2.trans hd₂'⟩)
    have hρ₂ : (l+1:ℝ)*ρ^2≤R₁ := by
      have hρ₁ : ρ≤1 := hρd.trans (hd₁₆₀.trans (by norm_num))
      have h := (mul_le_mul_of_nonneg_left hρ₁ hρ)
      rw [mul_one] at h
      exact (mul_le_mul_of_nonneg_left (by simpa only [sq] using h) (by positivity)).trans hρL
    have hFrame : E₀≤D+(W:ℝ)*Q := by
      refine (ginibreFrameFieldEnergy_le_quartic (ginibreFrameClosedTangentField x.1) hW').trans ?_
      exact add_le_add hRatio le_rfl
    let T := A*E₃+E*((l+1:ℝ)*ρ+ginibreRingClosedScalarClippedEnergy x.1 x.2.1 (ξ x.2.2) ρ)
    let T₀ := K+R₀/8-r/4
    let p := K*j+(K₄+E)*(W:ℝ)*Q
    let u := A*E₃+E*E₁
    let v₀ := E*Cₐ*E₂
    have hDexp : T+K*j+K₄*(W:ℝ)*Q≤E*(2*R₁+D)+p+u+v₀ := by
      have h₁ := mul_le_mul_of_nonneg_left hFrame hE.le
      have h₂ := mul_le_mul_of_nonneg_left hρL hE.le
      have h₃ := mul_le_mul_of_nonneg_left hρ₂ hE.le
      have h₄ := mul_le_mul_of_nonneg_left (hAngEn x.2.2) hE.le
      dsimp only [T,p,u,v₀,E₀,E₁,E₂,ginibreRingClosedScalarClippedEnergy] at *
      linarith only [h₁,h₂,h₃,h₄]
    refine hBound.trans ?_
    change ENNReal.ofReal (Real.exp T₀)*ENNReal.ofReal
      (F*‖G.det/G₀.det‖*Real.exp (K*j+K₄*(W:ℝ)*Q))≤_
    have hz : F*‖G.det/G₀.det‖*Real.exp (K*j+K₄*(W:ℝ)*Q)≤
        F*Real.exp (E*(2*R₁+D)+p+u+v₀) := by
      calc
        _ ≤ F*Real.exp T*Real.exp (K*j+K₄*(W:ℝ)*Q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDdet hFnon) (Real.exp_nonneg _)
        _ = F*Real.exp (T+K*j+K₄*(W:ℝ)*Q) := by
          rw [mul_assoc,← Real.exp_add]
          congr 2
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hDexp) hFnon
    refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hz)).trans_eq ?_
    change _=ENNReal.ofReal (Real.exp (T₀+E*(2*R₁+D)))*
      (ENNReal.ofReal (F*Real.exp p)*(ENNReal.ofReal (Real.exp u)*ENNReal.ofReal (Real.exp v₀)))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg T₀),
      ← ENNReal.ofReal_mul (Real.exp_nonneg u),← ENNReal.ofReal_mul (mul_nonneg hFnon (Real.exp_nonneg p)),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    simp only [Real.exp_add]
    ring
  have hMoment := hPt.mono fun x hx ↦ pow_le_pow_left' hx p₀
  refine (lintegral_mono_ae hMoment).trans ?_
  simp_rw [mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  let gh (y : S[k,l]×Y[k,l]) : ℝ≥0∞ := (g y.1)^p₀ * (h y.2)^p₀
  have hgp : Measurable (fun x ↦ (g x)^p₀) := hg.pow_const p₀
  have hgh : Measurable gh := (hgp.comp measurable_fst).mul (hhp.comp measurable_snd)
  change α^p₀*(∫⁻ x : Ω, (f x.1)^p₀ * gh x.2 ∂μ.prod (ν.prod (ω.withDensity w)))≤_
  rw [lintegral_prod_mul (hf.pow_const p₀).aemeasurable hgh.aemeasurable]
  unfold gh
  rw [lintegral_prod_mul hgp.aemeasurable hhp.aemeasurable]
  refine (mul_le_mul' le_rfl (mul_le_mul' hF (mul_le_mul' hS hY))).trans_eq ?_
  have hα : α^p₀=ENNReal.ofReal (Real.exp ((p₀:ℝ)*(-r/4)))*
      ENNReal.ofReal (Real.exp ((p₀:ℝ)*(K+R₀/8+E*(2*R₁+D)))) := by
    unfold α
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  rw [hα,mul_assoc]

end NHBandPoisson
