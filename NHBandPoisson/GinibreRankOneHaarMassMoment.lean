module

public import NHBandPoisson.GinibreMarkedHaarComparison
public import NHBandPoisson.GinibreRankOneRetainedHaarMassMoment
public import NHBandPoisson.GinibreRankOneMarkedContourError
public import NHBandPoisson.GinibreRankOneMarkedSoftChartError
public import NHBandPoisson.GinibreRankOneMarkedTubeUnits
public import NHBandPoisson.GinibreNormalizedGramClipping
public import NHBandPoisson.GinibreTranslatedSchurSupportBounds
public import NHBandPoisson.GinibreMicroscopicCalibrationError

/-! The full one-point Schur numerator obeys the block-mass moment
bound. The marked errors retain the same scale as the retained chart. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "M[" l "]" => J[l]→Matrix (Fin 1) (Fin 1) ℂ
local notation "U[" l "]" => J[l]→ComplexUnitary (Fin 1)

set_option maxHeartbeats 15000000 in
theorem exists_ginibreRankOneHaarMassMoment {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (m : ℕ) :
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n s : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η →
      ∀ (d : (Fin 1⊕Fin s)≃Site (1+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
        (a : ℂ),‖a‖^2≤1-δ →
      let z : Fin 1→ℂ := fun _ ↦ a
      let W := 1+n
      let N := W*(l+1)
      let h := (l+1:ℝ)/W
      let mark (A : M[l]) := (((ginibreRankOneGramMassDeviation A)^m:ℝ):ℂ)
      ‖ginibreSchurHaarMarkedValue d p z mark‖ₑ≤
        ENNReal.ofReal (N:ℝ)*(C*ENNReal.ofReal ((Real.sqrt h)^m)) := by
  obtain ⟨Θ₁,hΘ₁,Hcontour⟩ := exists_ginibreRankOneMarkedContourErrors_le_inverse_width hδ hδ' m
  obtain ⟨Θ₂,hΘ₂,Hsupport⟩ := exists_ginibreTranslatedSchur_supportBounds (sub_lt_self 1 hδ) 1 (by decide)
  let Θ := min Θ₁ (Θ₂^2)
  have hΘ : 0<Θ := lt_min hΘ₁ (sq_pos_of_pos hΘ₂)
  obtain ⟨W₂,r,ε₀,η₂,θ,C₂,hr,hε₀,hη₂,hθ,hC₂,Hretain⟩ :=
    exists_ginibreRankOneRetainedHaarMassMoment hδ hδ' hΘ m
  obtain ⟨η₁,W₁,hη₁,hW₁,Hcontour⟩ := Hcontour hr
  obtain ⟨rGram,hGram,Hclip⟩ := exists_ginibreFrameNormalizedGram_incrementChart_subset_clippingBox hε₀ 0
  obtain ⟨η₃,W₃,hη₃,hW₃,Hsoft⟩ :=
    exists_ginibreRankOneMarkedSoftChartError_le_inverse_width hδ hδ' hGram hθ hr m
  obtain ⟨W₄,η₄,hη₄,Htrue⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' 0
  obtain ⟨η₅,C₅,hη₅,hC₅,Hcal⟩ := exists_ginibreMicroscopicCalibration_abs_sub_one_le 1 (by decide)
  obtain ⟨W₆,hW₆⟩ := exists_nat_ge (max W₁ (max W₃ 4))
  let ws : Finset ℕ := {W₂,W₄,W₆}
  have hws : ws.Nonempty := ⟨W₆,by simp [ws]⟩
  let η := min 1 (min (min η₁ η₂) (min η₃ (min η₄ η₅)))
  let c₁ := ENNReal.ofReal ((1+C₅)/Real.pi)
  let C := 4+c₁*C₂
  have hC : C≠⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₂⟩
  refine ⟨ws.max' hws,η,C,lt_min zero_lt_one (lt_min (lt_min hη₁ hη₂) (lt_min hη₃ (lt_min hη₄ hη₅))),hC,?_⟩
  intro l n s hL hWidth hh d pv a ha z W N h mark
  have hW : 0<W := by unfold W; omega
  have hWR : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hN : 0<N := Nat.mul_pos hW l.succ_pos
  have hRat₁ : h≤min η₁ η₂ := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRat₂ : h≤min η₃ (min η₄ η₅) := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSmall : h≤1 := hh.trans (min_le_left _ _)
  have hRat (x : ℝ) (hx : h ≤ x) : ((l+1:ℕ):ℝ)/W ≤ x := by
    simpa only [h,Nat.cast_add,Nat.cast_one] using hx
  have hWide (w : ℕ) (hw : w∈ws) : w≤W := (Finset.le_max' ws w hw).trans hWidth
  have hLarge := hW₆.trans (Nat.cast_le.mpr (hWide W₆ (by simp [ws])))
  have hW₁' : W₁≤(W:ℝ) := (le_max_left _ _).trans hLarge
  have hW₃' : W₃≤(W:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hLarge)
  have hFour : (4:ℝ)≤W := (le_max_right _ _).trans ((le_max_right _ _).trans hLarge)
  have hTri : 4*(1:ℝ)/3+1≤(W:ℝ) := (by norm_num : 4*(1:ℝ)/3+1≤4).trans hFour
  have hn : 1≤n := by
    have hFour' : 4≤W := Nat.cast_le.mp hFour
    unfold W at hFour'
    omega
  let aFrame := ginibreTangentGramIncrementChart 0 l rGram
  have hFrame : aFrame⊆ginibreFrameClippingBox ε₀ := Hclip l
  have hFrameM : MeasurableSet aFrame := measurableSet_ginibreTangentGramIncrementChart 0 l rGram
  have ha' : δ≤1-‖a‖^2 := by linarith only [ha]
  obtain ⟨hP,hV,hU,χ,hχ,hχ01,hOne,hCut,hInt,hOrb⟩ :=
    Hretain hL (hWide W₂ (by simp [ws])) (hRat₁.trans (min_le_right _ _)) hε₀ le_rfl a ha' aFrame
  have hMu : ((ginibreFrameNormalizedTrueTangentMeasure 0 l W (‖a‖^2)).restrict
      (ginibreFrameClippingBox ε₀)).restrict aFrame=
      (ginibreFrameNormalizedTrueTangentMeasure 0 l W (‖a‖^2)).restrict aFrame := by
    rw [Measure.restrict_restrict hFrameM,inter_eq_left.mpr hFrame]
  rw [hMu] at hInt hOrb
  obtain ⟨hMass₀,hMass₁⟩ := Htrue hL (hWide W₄ (by simp [ws])) hW
    (hRat₂.trans ((min_le_right _ _).trans (min_le_left _ _))) (sq_nonneg ‖a‖) ha
  have hν₀ : ginibreFrameTrueTangentMeasure 0 l W (‖a‖^2) univ≠0 :=
    ((by norm_num : (0:ℝ≥0∞)<(2:ℝ≥0∞)⁻¹).trans_le hMass₀).ne'
  have ha₁ : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a]
  have hNear (i : Fin 1) : ‖z i-a‖≤min Θ₂ 0 := by simp [z,min_eq_right hΘ₂.le]
  have hSupport := Hsupport (l:=l) (n:=n) hL z a (fun _ ↦ ha₁) ha (ρ:=0) (θ:=Θ)
    le_rfl hNear (min_le_right Θ₁ _)
  let c : ℝ := (ginibreWishartTiltMass (W:ℝ) 1 n).toReal^(l+1)*Real.exp
    (((l+1:ℕ):ℝ)*((W:ℝ)*((1:ℕ):ℝ)*‖a‖^2+Real.log 2))
  have hc : 0≤c := by unfold c; positivity
  have hSupport' (Y : U[l]) (hY : χ Y≠0) :
      (∀ i,‖ginibreRingRadialShift z Y i‖≤2) ∧ ‖ginibreRingRadialReplacementPrefactor W n z Y‖≤c := by
    obtain ⟨hS,hP⟩ := hSupport Y (fun hy ↦ hY (hCut Y hy))
    exact ⟨hS,by simpa [c,W,mul_assoc] using hP⟩
  have hMark : Measurable mark := Complex.measurable_ofReal.comp
    (measurable_ginibreRankOneGramMassDeviation.pow_const m)
  have ht := ginibreRankOneHaarTranslatedTubeMarkedValue_eq_dense d pv hL a hδ hδ' ha hTri
    rGram r hr χ hχ hχ01 hν₀ hMass₁ mark hMark hc ha₁ (fun Y hY ↦ (hSupport' Y hY).1)
    (fun Y hY ↦ (hSupport' Y hY).2) hV hU hInt
  dsimp only at ht
  let P := (ginibrePositiveFramePartition (k:=1) (n:=l) W (‖a‖^2)).toReal
  let V := ginibreFlatPositiveFrameGaussianVolume 1 (l+1) W
  let F := (ginibreFlatPositiveFramePartition (k:=1) (n:=l) W).toReal
  let b := (V/F)*(ginibreDenseMoment (n*(l+1)) 1 N/ginibreDenseMoment (N-1) 1 N)
  let E := ENNReal.ofReal ((Real.sqrt h)^m)
  have hb : |b-1|≤C₅*h := Hcal l n hn (hRat₂.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hb₁ : |b|≤1+C₅ :=
    (by simpa only [sub_add_cancel,abs_one] using abs_add_le (b-1) 1 :
      |b|≤|b-1|+1).trans ((add_le_add (hb.trans (mul_le_of_le_one_right hC₅.le hSmall)) le_rfl).trans_eq (add_comm _ _))
  have hNorm : ‖(ginibreMicroscopicDividedScale 1 N:ℂ)*(b:ℂ)‖ₑ≤ENNReal.ofReal (N:ℝ)*c₁ := by
    rw [← ofReal_norm,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (ginibreMicroscopicDividedScale_pos 1 hN),← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    apply ENNReal.ofReal_le_ofReal
    have hScale : ginibreMicroscopicDividedScale 1 N=(N:ℝ)/Real.pi := by simp [ginibreMicroscopicDividedScale,ginibreTriangularDimension]
    rw [hScale]
    exact (mul_le_mul_of_nonneg_left hb₁ (by positivity)).trans_eq (by ring)
  let Tube := ginibreSchurHaarTranslatedTubeMarkedValue d pv z rGram r χ mark
  let μ := (ginibreFrameNormalizedTrueTangentMeasure 0 l W (‖a‖^2)).restrict aFrame
  let ν := ginibreTranslatedWishartTubeMeasure 0 l n r
  let H := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin 1))
  let X := GinibreHermitianComponent 1→RingIncrements (l+1)
  let B (x : X) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let f (x : (X×M[l])×U[l]) := (χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor W n (‖a‖^2) x.2*
    (ginibreCanonicalShiftedSchurIntegral a z W x.1.1 x.1.2 x.2*mark (B x.1.1))
  let α : ℂ := (((P/V)*(1/(ginibreFlatCompactNormalization (l+1) 1 n).re)*
    ginibreTangentFourierDeterminant l (‖a‖^2):ℝ):ℂ)
  let I := ∫ x,f x ∂(μ.prod ν).prod H
  have hT₀ : Tube=((ginibreMicroscopicDividedScale 1 N:ℂ)*(b:ℂ))*(α*I) := ht
  have hI : ‖α*I‖ₑ≤C₂*E := by
    rw [enorm_mul]
    exact (mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)).trans hOrb
  have hTube : ‖Tube‖ₑ≤ENNReal.ofReal (N:ℝ)*((c₁*C₂)*E) := by
    rw [hT₀,enorm_mul]
    calc
      _ ≤ (ENNReal.ofReal (N:ℝ)*c₁)*(C₂*E) := mul_le_mul' hNorm hI
      _ = ENNReal.ofReal (N:ℝ)*((c₁*C₂)*E) := by ac_rfl
  let K := ENNReal.ofReal ((((W:ℝ)*((l+1:ℕ):ℝ))^m))
  let G := ginibreSchurHaarMarkedValue d pv z mark
  let T := ginibreSchurHaarTranslatedMarkedValue d pv z rGram χ mark
  have hh₀ : 0<h := by unfold h; positivity
  have hE : E*K≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hEnvelope : ∀ᵐ u : ComplexUnitary (Fin 1⊕Fin s) ∂complexUnitaryHaar (Fin 1⊕Fin s),
      ‖mark (schurFlagRingBlockMass d (schurFlagUnitaryColumns u))‖ₑ≤E*K := by
    apply ae_of_all
    intro u
    have hDev := ginibreRankOneBlockMassDev_eq_gram d u
    have hMarkK := ginibreRankOneScaledBlockMassMark_le d m u
    have hS : 0<Real.sqrt h := Real.sqrt_pos.mpr hh₀
    have hEq : ‖mark (schurFlagRingBlockMass d (schurFlagUnitaryColumns u))‖ₑ=
        E*ginibreRankOneScaledBlockMassMark d m u := by
      have h₀ : 0≤(ginibreRankOneGramMassDeviation (schurFlagRingBlockMass d (schurFlagUnitaryColumns u)))^m :=
        pow_nonneg (norm_nonneg _) _
      rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg h₀]
      unfold E ginibreRankOneScaledBlockMassMark
      rw [← ENNReal.ofReal_mul (pow_nonneg hS.le _),← mul_pow,← hDev]
      have he : Real.sqrt (((l+1:ℕ):ℝ)/((1+n:ℕ):ℝ))=Real.sqrt h := by simp only [h,W,Nat.cast_add,Nat.cast_one]
      rw [he,mul_comm,div_mul_cancel₀ _ hS.ne']
    rw [hEq]
    exact mul_le_mul' le_rfl hMarkK
  obtain ⟨hI,hSoft⟩ := Hsoft hL hW₃' (hRat _ (hRat₂.trans (min_le_left _ _))) d pv a ha
  obtain ⟨hCont,hRad⟩ := Hcontour hL hW₁' (hRat _ (hRat₁.trans (min_le_left _ _))) d pv a ha Θ (min_le_left _ _)
  have hGT := enorm_ginibreSchurHaarMarkedValue_sub_translated_le d pv z (‖a‖^2) rGram Θ
    χ hχ hχ01 hCut mark hMark hE hEnvelope hI
  have hTT := enorm_ginibreHaarTranslatedMarked_sub_tube_le d pv z rGram r Θ χ hχ hχ01 hCut mark hMark hE hEnvelope
  have hErr : ‖G-Tube‖ₑ≤E*(4*ENNReal.ofReal (W:ℝ)⁻¹) := by
    have hTriangle := edist_triangle G T Tube
    simp only [edist_eq_enorm_sub] at hTriangle
    refine hTriangle.trans ((add_le_add hGT hTT).trans ?_)
    rw [mul_assoc E K,mul_assoc E K,← mul_add,mul_add K]
    apply mul_le_mul' le_rfl
    have H := add_le_add (add_le_add (hSoft χ hχ hχ01 hOne) hCont) hRad
    exact H.trans_eq (by ring)
  have hWN : ENNReal.ofReal (W:ℝ)⁻¹≤ENNReal.ofReal (N:ℝ) := by
    apply ENNReal.ofReal_le_ofReal
    exact (inv_le_one_of_one_le₀ ((by norm_num : (1:ℝ)≤4).trans hFour)).trans
      (by exact_mod_cast (Nat.succ_le_of_lt hN))
  have hTriangle := edist_triangle G Tube 0
  simp only [edist_eq_enorm_sub,sub_zero] at hTriangle
  refine hTriangle.trans ((add_le_add (hErr.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hWN))) hTube).trans_eq ?_)
  unfold C
  rw [show E*(4*ENNReal.ofReal (N:ℝ))=ENNReal.ofReal (N:ℝ)*(4*E) from by ac_rfl,← mul_add,← add_mul]

end NHBandPoisson
