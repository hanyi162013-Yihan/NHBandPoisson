module

public import NHBandPoisson.GinibreRetainedSchurCanonicalFlatEstimate
public import NHBandPoisson.GinibreScalarDecodedAngularChart
public import NHBandPoisson.GinibreSignedChartProduct
public import NHBandPoisson.GinibreCanonicalSchurSignedEstimate
public import NHBandPoisson.GinibreClosedAngularEndpointComparison
public import NHBandPoisson.GinibreMicroscopicSchurTransport
public import NHBandPoisson.GinibreRetainedOrbitalIntegration

/-! The canonical determinant estimate and the signed angular
transport can use the same decoded compact heat bridge. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "R[" k "," l "]" => (J[l] → M[k])
local notation "U[" k "," l "]" => (J[l] → G[k])
local notation "T[" k "]" => FlagLowerEntry (k+1)

attribute [local irreducible] ginibreCanonicalShiftedSchurIntegral

set_option maxHeartbeats 14500000 in
theorem exists_lintegral_ginibreRetainedSchurDecodedFlatEstimate {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {R₀ R₁ R₂ vMax rMax : ℝ}
    (hR₀ : 0≤R₀) (hR₁ : 0≤R₁) (hvMax : 0≤vMax) (hrMax : 0<rMax) :
    ∃ (d ε₀ η b₀ R CAngular CVolume CSource : ℝ) (W₀ : ℕ) (C : ℝ≥0∞),
      0<d ∧ 0<ε₀ ∧ 0<η ∧ 0<b₀ ∧ 0<R ∧ R≤rMax ∧ 0<CAngular ∧ 0<CVolume ∧ 0<CSource ∧ C≠⊤ ∧
    ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
      ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k] → ℂ, (∀ i, ‖z i‖≤1) →
      ∀ {ρ : ℝ}, 0≤ρ → ρ≤d → (∀ i, ‖z i-a‖≤ρ) →
      (l+1:ℝ)*ρ≤R₀*Real.sqrt ((l+1:ℝ)/W) →
      let z₀ := ((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2
      z₀≤R₂ →
      ∀ AFrame : Set X[k,l],
      let τ : ℝ := 3/(2*(W:ℝ)*(1-q))
      let t := (l+1:ℝ)*τ
      let p := (finRotate (l+1)).symm
      let β := ginibreAngularIncrementWeight q
      let A := ginibreCyclicCoordinateTransfer (k:=k+1) p β (1-β)
      let E := @ginibreProductExponential (k+1) J[l] _
      let S := ginibreCyclicTransferDomain (k:=k+1) (J:=J[l]) R
      let D := ((1-β)^(l+1)-(-β)^(l+1))^((k+1)*(k+1))
      let ω := ginibreSpectralHeatBridge (k+1) τ l
      ∃ (ξ : U[k,l] → R[k,l]) (v ψ : U[k,l] → ℝ)
        (hHerm : ∀ y i, (ξ y i).IsHermitian),
      Measurable v ∧ Measurable ψ ∧
      let γ (y : U[k,l]) (i : J[l]) := ginibreHermitianExponential (ξ y i) (hHerm y i)
      let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b₀) v
      let M (y : U[k,l]) := (ginibreAngularHeatCutoff b₀ y:ℂ)*ginibreComplexAngularMultiplier (v y) (ψ y)
      Measurable γ ∧
      Integrable M ω ∧
      (∫ y,‖M y-1‖ ∂ω)≤CAngular*(t+Real.sqrt ((l+1:ℝ)/W)) ∧
      (∫ y,|(M y).re-1| ∂ω)≤CAngular*(t+(l+1:ℝ)/W) ∧
      (∀ᵐ y ∂ω.restrict {y | ∀ i, ginibreAngularStepEnergy (y i)<b₀},
        ginibreOrderedFinProduct (γ y)=1) ∧
      let μH := (Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar F[k])).map ginibreClosedIncrements
      let cH : ℝ := ginibreUnitarySpectralHeatPeak (k+1) t/(D*(ginibreHeatGaussianPrefactor (k+1) τ)^(l+1))
      let VH := ginibreAngularGaussianVolume (k+1) l q W
      0<VH ∧ 0<cH ∧ |cH/VH-1|≤CVolume*t ∧
      ∃ F₀ : U[k,l]→ℂ,Continuous F₀ ∧ F₀.support⊆E '' S ∧
        (∀ x∈S,F₀ (E x)=(ginibreAngularHeatCutoff b₀ (E (A x)):ℂ)*
          Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) ∧
      (∀ {Y₀ : Type} [MeasurableSpace Y₀] (η₀ : Measure Y₀) [SFinite η₀],
        ∀ mark : Y₀×U[k,l]→ℂ, Measurable mark →
        Integrable (fun y : Y₀×U[k,l] ↦ M y.2*mark (y.1,γ y.2)) (η₀.prod ω) →
        Integrable (fun y : Y₀×U[k,l] ↦ F₀ y.2*mark y) (η₀.prod μH) ∧
        (∫ y : Y₀×U[k,l],F₀ y.2*mark y ∂η₀.prod μH)=
          (cH:ℂ)*(∫ y : Y₀×U[k,l],M y.2*mark (y.1,γ y.2) ∂η₀.prod ω)) ∧
      let h := (l+1:ℝ)/W
      let μ := ((ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict
        (ginibreFrameClippingBox ε)).restrict AFrame
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube d)
      let m := μ.prod (ν.prod (ω.withDensity w))
      let Ω := X[k,l]×R[k,l]×U[k,l]
      (∀ a₀ : Ω → G[k], Measurable a₀ →
      let Y (x : Ω) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
      ∀ (Z : M[k]) (σ : ℝ),
      σ^2=((l+1:ℝ)*W)⁻¹ → ginibreHilbertSchmidtSq Z≤R₁ →
      Matrix.diagonal z=a • (1:M[k])+(σ:ℂ) • Z →
      let B (x : Ω) := ginibreNormalizeSchurMassField
        (anchoredConeField (ginibreFrameClosedAnchoredReadout x.1))
      let Q (x : Ω) := ginibreGramBlockAmplitude (B x)
      let Qperp (x : Ω) := ginibreGramBlockComplement (B x)
      let R (x : Ω) (i : J[l]) := x.2.1 i-ginibreRingRadialShift z (Y x) i
      let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F[k]×F[k]))
      let T (t : T[k] → ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
      let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card T[k])
      (∫⁻ x : Ω, ENNReal.ofReal ‖(c:ℂ)*(∫ t : T[k] → ℂ,
        (ginibreRingPhysicalSchurTriangularWeight x.1 a z W t:ℂ)*
          (ginibreRingSpecialRadialFactor z (a • (1:M[k])+T t) (Q x) (Qperp x) (R x) (Y x)/Δ))-
        (Real.exp (-z₀):ℂ)‖ ∂m)≤C*(ENNReal.ofReal h)^(1/2:ℝ)) ∧
      (∀ a₀ : X[k,l]×R[k,l]→G[k], Measurable a₀ →
      ∀ (Z : M[k]) (σ : ℝ),
      σ^2=((l+1:ℝ)*W)⁻¹ → ginibreHilbertSchmidtSq Z≤R₁ →
      Matrix.diagonal z=a • (1:M[k])+(σ:ℂ) • Z →
      let P := X[k,l]×R[k,l]
      let mark (y : P×U[k,l]) := ginibreCanonicalShiftedSchurIntegral a z W y.1.1 y.1.2
        (ginibreClosedHeightReadout (a₀ y.1) y.2)
      let c : ℂ := Real.exp (-z₀)
      let μν := μ.prod ν
      Integrable (fun y : P×U[k,l] ↦ F₀ y.2*mark y) (μν.prod μH) ∧
      ‖(∫ y : P×U[k,l],F₀ y.2*mark y ∂μν.prod μH)-
        (cH:ℂ)*((μν.real univ:ℝ):ℂ)*c‖ₑ ≤
        ‖(cH:ℂ)‖ₑ*(C*(ENNReal.ofReal h)^(1/2:ℝ)+
          μν univ*‖c‖ₑ*ENNReal.ofReal (CAngular*(t+Real.sqrt h))) ∧
      ‖(∫ y : P×U[k,l],F₀ y.2*mark y ∂μν.prod μH)/(cH:ℂ)-
        ((μν.real univ:ℝ):ℂ)*c‖ₑ ≤
        C*(ENNReal.ofReal h)^(1/2:ℝ)+
          μν univ*‖c‖ₑ*ENNReal.ofReal (CAngular*(t+Real.sqrt h))) ∧
      ∀ (u : F[k]→ℂ), ‖u‖≤vMax →
      ∀ (Z : M[k]) (σ : ℝ),
      σ^2=((l+1:ℝ)*W)⁻¹ → ginibreHilbertSchmidtSq Z≤R₁ →
      Matrix.diagonal z=a • (1:M[k])+(σ:ℂ) • Z →
      let P := X[k,l]×R[k,l]
      let c : ℂ := Real.exp (-z₀)
      let μν := μ.prod ν
      (∀ U₀ : G[k],
      let r (y : U[k,l]) := ginibreCenteredMicroscopicTrace a u W (ginibreClosedHeightReadout U₀ y)-
        ginibreOrbitalTrace (Matrix.diagonal u) U₀
      let mark (y : P×U[k,l]) := Complex.exp (r y.2)*ginibreCanonicalShiftedSchurIntegral
        a z W y.1.1 y.1.2 (ginibreClosedHeightReadout U₀ y.2)
      Integrable (fun y : P×U[k,l] ↦ F₀ y.2*mark y) (μν.prod μH) ∧
      (∫⁻ y : P×U[k,l],‖F₀ y.2*mark y‖ₑ ∂μν.prod μH)≤
        ‖(cH:ℂ)‖ₑ*(C*(ENNReal.ofReal h)^(1/2:ℝ)+
          μν univ*‖c‖ₑ*(ENNReal.ofReal CSource)^(1/2:ℝ)) ∧
      ‖(∫ y : P×U[k,l],F₀ y.2*mark y ∂μν.prod μH)/(cH:ℂ)-
        ((μν.real univ:ℝ):ℂ)*c‖ₑ ≤
        C*(ENNReal.ofReal h)^(1/2:ℝ)+
          μν univ*‖c‖ₑ*(ENNReal.ofReal (3*CSource*Real.sqrt h)+
            ENNReal.ofReal (CAngular*(t+Real.sqrt h)))) ∧
      let H := complexUnitaryHaar F[k]
      let w₀ (U₀ : G[k]) := Complex.exp (ginibreOrbitalTrace (Matrix.diagonal u) U₀)
      let mark (y : G[k]×(P×U[k,l])) :=
        F₀ y.2.2*Complex.exp (ginibreCenteredMicroscopicTrace a u W
          (ginibreClosedHeightReadout y.1 y.2.2))*ginibreCanonicalShiftedSchurIntegral a z W
          y.2.1.1 y.2.1.2 (ginibreClosedHeightReadout y.1 y.2.2)
      Integrable mark (H.prod (μν.prod μH)) ∧
      ‖(∫ y : G[k]×(P×U[k,l]),mark y ∂H.prod (μν.prod μH))/(cH:ℂ)-
        (∫ U₀,w₀ U₀ ∂H)*(((μν.real univ:ℝ):ℂ)*c)‖ₑ≤
        ENNReal.ofReal (Real.exp (2*(((k+1:ℕ):ℝ)^4)*vMax^2))*
          (C*(ENNReal.ofReal h)^(1/2:ℝ)+
            μν univ*‖c‖ₑ*(ENNReal.ofReal (3*CSource*Real.sqrt h)+
              ENNReal.ofReal (CAngular*(t+Real.sqrt h)))) := by
  obtain ⟨d,hd,Hflat⟩ :=
    exists_lintegral_ginibreRetainedSchurCanonicalFlatEstimate hδ hδ' k hR₁
  obtain ⟨R,b₀,T,D₀,B,AHeight,AWind,CAngular,ηS,hR,hRd,hb₀,hT,hD₀,hB,hAH,hAW,hCAngular,hηS,Hchart⟩ :=
    exists_ginibreScalarDecodedAngularChart_with_source (k+1) (Nat.succ_pos _) 2 le_rfl hδ hδ' (lt_min hd hrMax) hvMax
  obtain ⟨TV,CV,hTV,hCV,Hvolume⟩ := exists_ginibreAngularEndpointComparison (k+1)
  let Aτ : ℝ := 3/(2*δ)
  have hAτ : 0<Aτ := by unfold Aτ; positivity
  obtain ⟨ε₀,η,W₀,C,hε₀,hη,hC,Hflat⟩ :=
    Hflat (R₂:=R₂) hAτ hD₀ hB.le hR₀ hAH.le hAW.le
  refine ⟨d,ε₀,min η (min ηS (min T TV/Aτ)),b₀,R,CAngular,CV,B,W₀,C,hd,hε₀,
    lt_min hη (lt_min hηS (div_pos (lt_min hT hTV) hAτ)),hb₀,hR,hRd.trans (min_le_right _ _),hCAngular,hCV,hB,hC,?_⟩
  intro l W hL hW₀ hW q ε hq hBulk hε hCut hRatio a ha z hz ρ hρ hρd hOff hρr z₀ hz₀
    AFrame τ t p β A E S D ω
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hqδ : δ≤1-q := by linarith only [hBulk]
  have hτ : 0<τ := by
    have hq' := hδ.trans_le hqδ
    unfold τ
    positivity
  have hτW : τ≤Aτ/W := by
    have hden : 2*δ≤2*(1-q) := by linarith only [hqδ]
    have hdiv : (3:ℝ)/(2*(1-q))≤3/(2*δ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have hEq : τ=(3/(2*(1-q)))/W := by
      rw [div_div]
      unfold τ
      congr 1
      ring
    rw [hEq]
    exact div_le_div_of_nonneg_right hdiv hW'.le
  have htA : t≤Aτ*((l+1:ℝ)/W) := by
    unfold t
    calc
      (l+1:ℝ)*τ ≤ (l+1:ℝ)*(Aτ/W) := mul_le_mul_of_nonneg_left hτW (by positivity)
      _ = Aτ*((l+1:ℝ)/W) := by ring
  have htMin : t≤min T TV := calc
    t ≤ Aτ*((l+1:ℝ)/W) := htA
    _ ≤ Aτ*(min T TV/Aτ) := mul_le_mul_of_nonneg_left (hRatio.trans ((min_le_right _ _).trans (min_le_right _ _))) hAτ.le
    _ = min T TV := by field_simp
  have htT := htMin.trans (min_le_left _ _)
  obtain ⟨ξ,v,ψ,hHerm,hξ,hv,hψ,hNormMin,hEnergy,hγ,hClosed,hw,hHeight,hWind,hMI,hErr,hReal,hExpV,hSource,hTest⟩ :=
    Hchart l (by omega) q ⟨hq,hBulk⟩ W hW' htT
  have hNorm (x : U[k,l]) (i : J[l]) : ginibreMatrixOperatorNorm (ξ x i)≤d :=
    (hNormMin x i).trans (min_le_left _ _)
  let γ (y : U[k,l]) (i : J[l]) := ginibreHermitianExponential (ξ y i) (hHerm y i)
  let M (y : U[k,l]) := (ginibreAngularHeatCutoff b₀ y:ℂ)*ginibreComplexAngularMultiplier (v y) (ψ y)
  let μ₀ := Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar F[k])
  let U := @ginibreClosedIncrements G[k] _ l
  let μH := μ₀.map U
  let cH : ℝ := ginibreUnitarySpectralHeatPeak (k+1) t/(D*(ginibreHeatGaussianPrefactor (k+1) τ)^(l+1))
  let Z (x : J[l]×(F[k]×F[k])→ℝ) :=
    (ginibreAngularHeatCutoff b₀ (E (A x)):ℂ)*
      Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))
  let VH := ginibreAngularGaussianVolume (k+1) l q W
  have hEndpoint : 0<VH ∧ 0<cH ∧ |cH/VH-1|≤CV*t := by
    have hb : q<1 := by linarith only [hBulk,hδ]
    have hτEq : 3/(2*(W:ℝ)*(1-q))=τ := by unfold τ; ring
    have htV : (l+1:ℝ)*(3/(2*(W:ℝ)*(1-q)))≤TV := by
      rw [hτEq]
      exact htMin.trans (min_le_right _ _)
    simpa only [hτEq,VH,cH,D,β,t] using Hvolume l q W hq hb hW' htV
  have hcH : (cH:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hEndpoint.2.1.ne'
  have hU : Measurable U := measurable_ginibreClosedIncrements l
  let _ : IsProbabilityMeasure μ₀ := by unfold μ₀; infer_instance
  let _ : IsProbabilityMeasure μH := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) hτ l
  have hM : Measurable M :=
    (Complex.measurable_ofReal.comp (continuous_ginibreAngularHeatCutoff b₀).measurable).mul
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hv).add
        ((Complex.measurable_ofReal.comp hψ).const_mul Complex.I)))
  have hEx (y : U[k,l]) : E (ginibreCyclicCoordinateEncode (ξ y))=γ y :=
    ginibreProductExponential_encode_of_exp (ξ y) (hHerm y) (γ y) (fun _ ↦ rfl)
  obtain ⟨F₀,hF₀,hF₀S,hF₀On,hProduct⟩ := exists_integral_ginibreSignedChart_product μH ω E S Z γ hγ
    (fun y ↦ (cH:ℂ)*M y) (hM.const_mul _) (hMI.const_mul _) (fun mark hm ↦ by
      obtain ⟨F,hF,hFS,hFOn,hFInt⟩ := hTest mark hm
      refine ⟨F,hF,hFS,hFOn,?_⟩
      have hLeft : (∫ x,F x ∂μH)=∫ x,F (U x) ∂μ₀ :=
        integral_map hU.aemeasurable hF.aestronglyMeasurable
      rw [hLeft]
      have hRight (y : U[k,l]) : (cH:ℂ)*M y*mark (γ y)=
          (cH:ℂ)*(M y*mark (E (ginibreCyclicCoordinateEncode (ξ y)))) := by
        rw [hEx,mul_assoc]
      calc
        _ = (cH:ℂ)*(∫ y,M y*mark (E (ginibreCyclicCoordinateEncode (ξ y))) ∂ω) := hFInt
        _ = _ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y ↦ (hRight y).symm))
  have hPoint := Hflat hL hW₀ hW hq hBulk hε hCut hτ (hRatio.trans (min_le_left _ _)) htA
    a ha z hz hρ hρd hOff hρr hz₀ hb₀ v hv ξ hξ hHerm hNorm hEnergy hγ hw hClosed
    (by simpa using hHeight) hWind
  let μF := ginibreFrameNormalizedTrueTangentMeasure k l W q
  let μBox := μF.restrict (ginibreFrameClippingBox (k:=k) (n:=l) ε)
  let μ := μBox.restrict AFrame
  have hμBox : μ≤μBox := Measure.restrict_le_self
  let νW := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let ν := νW.restrict (ginibreScalarWishartTube (k:=k) (l:=l) d)
  have hμ : μF univ≤1 := by
    unfold μF ginibreFrameNormalizedTrueTangentMeasure
    rw [Measure.smul_apply,smul_eq_mul]
    let b := ginibreFrameTrueTangentMeasure k l W q univ
    change b⁻¹*b≤1
    by_cases hb : b=0
    · simp [hb]
    by_cases hb' : b=⊤
    · simp [hb']
    · rw [ENNReal.inv_mul_cancel hb hb']
  let _ : IsFiniteMeasure μF := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure μ := by unfold μ μBox; infer_instance
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let _ : IsProbabilityMeasure νW := by unfold νW; infer_instance
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b₀) v
  have hMeasure (dω : U[k,l]→ℝ≥0∞) :
      μ.prod (ν.prod (ω.withDensity dω))≤μBox.prod (ν.prod (ω.withDensity dω)) := by
    let _ : SFinite ω := inferInstance
    let _ : SFinite ν := inferInstance
    let _ : SFinite (ω.withDensity dω) := Measure.withDensity.instSFinite
    exact Measure.prod_mono hμBox le_rfl
  let D₁ := C*(ENNReal.ofReal ((l+1:ℝ)/W))^(1/2:ℝ)
  have hD₁ : D₁≠⊤ := ENNReal.mul_ne_top hC
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hErr' : (∫⁻ y,‖M y-1‖ₑ ∂ω)≤ENNReal.ofReal (CAngular*(t+Real.sqrt ((l+1:ℝ)/W))) := by
    simp_rw [← ofReal_norm]
    have hI₁ : Integrable (fun y : U[k,l] ↦ ‖M y-1‖) ω :=
      (hMI.sub (integrable_const (1:ℂ))).norm
    rw [← ofReal_integral_eq_lintegral_ofReal hI₁ (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hErr
  refine ⟨ξ,v,ψ,hHerm,hv,hψ,hγ,hMI,hErr,hReal,hClosed,hEndpoint.1,hEndpoint.2.1,hEndpoint.2.2,F₀,hF₀,hF₀S,hF₀On,?_,?_,?_,?_⟩
  · intro Y₀ _ η₀ _ mark hm hRight
    have hRight' : Integrable (fun y : Y₀×U[k,l] ↦ (cH:ℂ)*M y.2*mark (y.1,γ y.2)) (η₀.prod ω) :=
      (hRight.const_mul (cH:ℂ)).congr (ae_of_all _ fun y ↦
        (mul_assoc (cH:ℂ) (M y.2) (mark (y.1,γ y.2))).symm)
    obtain ⟨hLeft,hEq⟩ := hProduct η₀ mark hm hRight'
    refine ⟨hLeft,?_⟩
    calc
      _ = ∫ y : Y₀×U[k,l],(cH:ℂ)*M y.2*mark (y.1,γ y.2) ∂η₀.prod ω := hEq
      _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_assoc _ _ _)
  · intro a₀ ha₀ Y A₀ σ hσ hA₀ hDiag
    exact (lintegral_mono' (hMeasure w) le_rfl).trans
      (hPoint a₀ ha₀ A₀ σ hσ hA₀ hDiag)
  · intro a₀ ha₀ A₀ σ hσ hA₀ hDiag P mark c μν
    have hA : Measurable (fun x : X[k,l]×R[k,l]×U[k,l] ↦ a₀ (x.1,x.2.1)) :=
      ha₀.comp (measurable_fst.prodMk measurable_snd.fst)
    have hL₁ : (∫⁻ x : X[k,l]×R[k,l]×U[k,l],
        ‖ginibreCanonicalShiftedSchurIntegral a z W x.1 x.2.1
          (ginibreClosedHeightReadout (a₀ (x.1,x.2.1)) (γ x.2.2))-c‖ₑ
          ∂μ.prod (ν.prod (ω.withDensity w)))≤D₁ := by
      refine (lintegral_mono' (hMeasure w) le_rfl).trans ?_
      simpa only [← ofReal_norm,ginibreCanonicalShiftedSchurIntegral,
        ginibreCanonicalShiftedSchurIntegrand] using
        hPoint (fun x ↦ a₀ (x.1,x.2.1)) hA A₀ σ hσ hA₀ hDiag
    obtain ⟨hI,_,hBound⟩ := integrable_and_enorm_ginibreCanonicalShiftedSchurIntegral_sub_le
      μ ν ω b₀ v ψ hv hψ γ hγ a₀ ha₀ a z W c hD₁ hMI hL₁
    have hMarkY : Measurable (fun y : P×U[k,l] ↦ ginibreClosedHeightReadout (a₀ y.1) y.2) :=
      (measurable_ginibreClosedHeightReadout l).comp ((ha₀.comp measurable_fst).prodMk measurable_snd)
    let read (y : P×U[k,l]) : X[k,l]×R[k,l]×U[k,l] :=
      (y.1.1,y.1.2,ginibreClosedHeightReadout (a₀ y.1) y.2)
    have hRead : Measurable read := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk hMarkY)
    have hMark : Measurable mark := (measurable_ginibreCanonicalShiftedSchurIntegral a z W).comp hRead
    have hI' : Integrable (fun y : P×U[k,l] ↦ (cH:ℂ)*M y.2*mark (y.1,γ y.2)) (μν.prod ω) :=
      (hI.const_mul (cH:ℂ)).congr (ae_of_all _ fun y ↦
        (mul_assoc (cH:ℂ) (M y.2) (mark (y.1,γ y.2))).symm)
    have hTrans := hProduct μν mark hMark hI'
    have hIntegral : (∫ y : P×U[k,l],F₀ y.2*mark y ∂μν.prod μH)=
        (cH:ℂ)*(∫ y : P×U[k,l],M y.2*mark (y.1,γ y.2) ∂μν.prod ω) := by
      refine hTrans.2.trans ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_assoc _ _ _)
    have hErrTotal := hBound.trans (add_le_add le_rfl (mul_le_mul' le_rfl hErr'))
    refine ⟨hTrans.1,?_,?_⟩
    · rw [hIntegral,mul_assoc (cH:ℂ),← mul_sub,enorm_mul]
      exact mul_le_mul' le_rfl hErrTotal
    · rw [hIntegral,mul_div_cancel_left₀ _ hcH]
      exact hErrTotal
  · intro u hu A₀ σ hσ hA₀ hDiag P c μν
    let r (U₀ : G[k]) (y : U[k,l]) := ginibreCenteredMicroscopicTrace a u W
      (ginibreClosedHeightReadout U₀ y)-ginibreOrbitalTrace (Matrix.diagonal u) U₀
    let f (U₀ : G[k]) (y : P×U[k,l]) := F₀ y.2*(Complex.exp (r U₀ y.2)*
      ginibreCanonicalShiftedSchurIntegral a z W y.1.1 y.1.2 (ginibreClosedHeightReadout U₀ y.2))
    let E₁ := D₁+μν univ*‖c‖ₑ*(ENNReal.ofReal (3*B*Real.sqrt ((l+1:ℝ)/W))+
      ENNReal.ofReal (CAngular*(t+Real.sqrt ((l+1:ℝ)/W))))
    let E₂ := ‖(cH:ℂ)‖ₑ*(D₁+μν univ*‖c‖ₑ*(ENNReal.ofReal B)^(1/2:ℝ))
    have hFixed (U₀ : G[k]) :
        Integrable (f U₀) (μν.prod μH) ∧
        (∫⁻ y : P×U[k,l],‖f U₀ y‖ₑ ∂μν.prod μH)≤E₂ ∧
        ‖(∫ y : P×U[k,l],f U₀ y ∂μν.prod μH)/(cH:ℂ)-((μν.real univ:ℝ):ℂ)*c‖ₑ≤E₁ := by
      let bR (x : U[k,l]) := r U₀ (γ x)
      let S₀ : Set U[k,l] := {x | ∀ i,ginibreAngularStepEnergy (x i)<b₀}
      let cut := ginibreAngularHeatCutoff (k:=k+1) (I:=J[l]) b₀
      have hr : Measurable (r U₀) :=
        ((measurable_ginibreCenteredMicroscopicTrace a u W).comp
          ((measurable_ginibreClosedHeightReadout l).comp (measurable_const.prodMk measurable_id))).sub
            measurable_const
      have hbR : Measurable bR := hr.comp hγ
      have hS₀ : MeasurableSet S₀ := by
        have he : S₀=⋂ i : J[l],{x | ginibreAngularStepEnergy (x i)<b₀} := by
          ext x
          simp [S₀]
        rw [he]
        exact MeasurableSet.iInter fun i ↦ measurableSet_lt
          (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
      have hOffCut (x : U[k,l]) (hx : x∉S₀) : cut x=0 := by
        obtain ⟨i,hi⟩ : ∃ i,b₀≤ginibreAngularStepEnergy (x i) := by
          simpa only [S₀,mem_ofPred_eq,not_forall,not_lt] using hx
        exact ginibreAngularHeatCutoff_eq_zero hb₀ x i hi
      have ha₁ : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a,sq_nonneg (‖a‖-1)]
      have hWidth := hRatio.trans ((min_le_right _ _).trans (min_le_left _ _))
      obtain ⟨hR₂,hR₄⟩ := hSource hL a u ha₁ hu hWidth U₀
      have hPos : 0<(l+1:ℝ)/W := by positivity
      have hSq : (Real.sqrt ((l+1:ℝ)/W))^2=(l+1:ℝ)/W := Real.sq_sqrt hPos.le
      obtain ⟨hM',hw',hI',hMassM',hErrM'⟩ := integrable_and_lintegral_enorm_sub_one_ginibreDecodedMicroscopicWeight
        ω S₀ hS₀ cut v ψ bR (continuous_ginibreAngularHeatCutoff b₀).measurable hv hψ hbR
        (ginibreAngularHeatCutoff_mem_Icc b₀) hOffCut hB.le (Real.sqrt_pos.mpr hPos) hExpV
        (by rw [hSq]; exact hR₂) hR₄
      let v' (y : U[k,l]) := v y+(bR y).re
      have hv' : Measurable v' := hv.add (Complex.measurable_re.comp hbR)
      let w' := ginibreAngularAbsoluteLikelihood cut v'
      have hPoint' := Hflat hL hW₀ hW hq hBulk hε hCut hτ (hRatio.trans (min_le_left _ _)) htA
        a ha z hz hρ hρd hOff hρr hz₀ hb₀ v' hv' ξ hξ hHerm hNorm hEnergy hγ hw' hClosed
        (by simpa using hHeight) hWind (fun _ ↦ U₀) measurable_const A₀ σ hσ hA₀ hDiag
      have hL₁ : (∫⁻ x : X[k,l]×R[k,l]×U[k,l],
          ‖ginibreCanonicalShiftedSchurIntegral a z W x.1 x.2.1
            (ginibreClosedHeightReadout U₀ (γ x.2.2))-c‖ₑ
            ∂μ.prod (ν.prod (ω.withDensity w')))≤D₁ := by
        refine (lintegral_mono' (hMeasure w') le_rfl).trans ?_
        simpa only [← ofReal_norm,ginibreCanonicalShiftedSchurIntegral,
          ginibreCanonicalShiftedSchurIntegrand] using hPoint'
      have hTrans (f : P×U[k,l]→ℂ) (hf : Measurable f)
          (hI : Integrable (fun y : P×U[k,l] ↦ M y.2*f (y.1,γ y.2)) (μν.prod ω)) :
          Integrable (fun y : P×U[k,l] ↦ F₀ y.2*f y) (μν.prod μH) ∧
          (∫ y : P×U[k,l],F₀ y.2*f y ∂μν.prod μH)=
            (cH:ℂ)*(∫ y : P×U[k,l],M y.2*f (y.1,γ y.2) ∂μν.prod ω) := by
        have hI₀ : Integrable (fun y : P×U[k,l] ↦ (cH:ℂ)*M y.2*f (y.1,γ y.2)) (μν.prod ω) :=
          (hI.const_mul (cH:ℂ)).congr (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)
        obtain ⟨hF,hEq⟩ := hProduct μν f hf hI₀
        refine ⟨hF,hEq.trans ?_⟩
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_assoc _ _ _)
      obtain ⟨hInt,hAbs,hBound⟩ := integrable_and_enorm_ginibreMicroscopicSchurTransport_sub_le
        μ ν ω μH b₀ v ψ hv hψ γ hγ (r U₀) hr U₀ a z W F₀ hF₀.measurable hEndpoint.2.1 c hD₁ hM' hI' hL₁ hTrans
      exact ⟨hInt,hAbs.trans (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hMassM'))),
        hBound.trans (add_le_add le_rfl (mul_le_mul' le_rfl
        (hErrM'.trans (add_le_add le_rfl hErr'))))⟩
    refine ⟨hFixed,?_⟩
    intro H w₀ mark
    let FH (y : G[k]×(P×U[k,l])) := f y.1 y.2
    let YH (y : G[k]×(P×U[k,l])) := ginibreClosedHeightReadout y.1 y.2.2
    have hYH : Measurable YH := (measurable_ginibreClosedHeightReadout l).comp
      (measurable_fst.prodMk measurable_snd.snd)
    let read (y : G[k]×(P×U[k,l])) : X[k,l]×R[k,l]×U[k,l] := (y.2.1.1,y.2.1.2,YH y)
    have hRead : Measurable read := measurable_snd.fst.fst.prodMk
      (measurable_snd.fst.snd.prodMk hYH)
    let Orb := ginibreOrbitalTrace (Matrix.diagonal u)
    have hOrb : Continuous Orb := continuous_ginibreOrbitalTrace _
    have hSrc : Measurable (fun y : G[k]×(P×U[k,l]) ↦
        ginibreCenteredMicroscopicTrace a u W (YH y)-Orb y.1) :=
      ((measurable_ginibreCenteredMicroscopicTrace a u W).comp hYH).sub (hOrb.measurable.comp measurable_fst)
    have hFH : Measurable FH := (hF₀.measurable.comp measurable_snd.snd).mul
      ((Complex.measurable_exp.comp hSrc).mul
        ((measurable_ginibreCanonicalShiftedSchurIntegral a z W).comp hRead))
    let K₀ := Real.exp (2*(((k+1:ℕ):ℝ)^4)*vMax^2)
    have hw₀ : Continuous w₀ := Complex.continuous_exp.comp hOrb
    have hwI : Integrable w₀ H := hw₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hwB (U₀ : G[k]) : ‖w₀ U₀‖ₑ≤ENNReal.ofReal K₀ := by
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      change ‖Complex.exp (Orb U₀)‖≤K₀
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((re_ginibreOrbitalTrace_le_drift _ _).trans
        (ginibreOrbitalDriftBound_diagonal_le u hu))
    have hFin : E₂≠⊤ := ENNReal.mul_ne_top enorm_ne_top (ENNReal.add_ne_top.mpr
      ⟨hD₁,ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) enorm_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)⟩)
    obtain ⟨hI,hB⟩ := integrable_and_enorm_integral_ginibreOrbitalFibers_sub_le
      H (μν.prod μH) FH hFH w₀ hw₀.measurable hwI (((μν.real univ:ℝ):ℂ)*c) (cH:ℂ)
      ENNReal.ofReal_ne_top hFin hwB (fun U₀ ↦ (hFixed U₀).2.1) (fun U₀ ↦ (hFixed U₀).2.2)
    have hPe (y : G[k]×(P×U[k,l])) : w₀ y.1*FH y=mark y := by
      let E := ginibreCenteredMicroscopicTrace a u W (YH y)
      have hE : Complex.exp (Orb y.1)*Complex.exp (E-Orb y.1)=Complex.exp E := by
        rw [← Complex.exp_add]
        congr 1
        ring
      change Complex.exp (Orb y.1)*(F₀ y.2.2*(Complex.exp (E-Orb y.1)*
        ginibreCanonicalShiftedSchurIntegral a z W y.2.1.1 y.2.1.2 (YH y)))=_
      rw [show Complex.exp (Orb y.1)*(F₀ y.2.2*(Complex.exp (E-Orb y.1)*
          ginibreCanonicalShiftedSchurIntegral a z W y.2.1.1 y.2.1.2 (YH y)))=
        F₀ y.2.2*(Complex.exp (Orb y.1)*Complex.exp (E-Orb y.1))*
          ginibreCanonicalShiftedSchurIntegral a z W y.2.1.1 y.2.1.2 (YH y) by ring,
        hE]
    refine ⟨hI.congr (ae_of_all _ hPe),?_⟩
    have hPE : (∫ y : G[k]×(P×U[k,l]),w₀ y.1*FH y ∂H.prod (μν.prod μH))=
        ∫ y : G[k]×(P×U[k,l]),mark y ∂H.prod (μν.prod μH) :=
      integral_congr_ae (ae_of_all _ hPe)
    rw [← hPE]
    exact hB

end NHBandPoisson
