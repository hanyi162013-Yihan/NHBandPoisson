module

public import NHBandPoisson.GinibreRankOneRetainedScalar
public import NHBandPoisson.GinibreRankOneRetainedWeightedMoments
public import NHBandPoisson.GinibreScalarRetainedChartMoment
public import NHBandPoisson.GinibreSignedChartProduct
public import NHBandPoisson.GinibreSignedMarkedChartEstimate

/-! On the decoded absolute angular chart, each fixed power of the
rank-one mass mark retains its wide-band scale under the actual scalar
Schur determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent 1→RingIncrements (l+1)
local notation "R[" l "]" => J[l]→Matrix (Fin 1) (Fin 1) ℂ
local notation "U[" l "]" => J[l]→ComplexUnitary (Fin 1)
local notation "G" => ComplexUnitary (Fin 1)
local notation "P[" l "]" => X[l]×R[l]×U[l]

attribute [local irreducible] ginibreCanonicalShiftedSchurIntegral ginibreRingClosedScalarNormalized

set_option maxHeartbeats 11000000 in
theorem exists_ginibreRankOneDecodedMassMoment {δ Rmax : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hRmax : 0<Rmax)
    (m : ℕ) :
    ∃ (W₀ : ℕ) (d R b ε₀ η : ℝ) (C : ℝ≥0∞),0<d ∧ 0<R ∧ R≤Rmax ∧ 0<b ∧ 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {l W : ℕ},3≤l+1 → W₀≤W → 0<W → (l+1:ℝ)/W≤η →
      ∀ {ε : ℝ},0<ε → ε≤ε₀ → ∀ a : ℂ,δ≤1-‖a‖^2 →
      let q := ‖a‖^2
      let τ := 3/(2*(W:ℝ)*(1-q))
      let ω := ginibreSpectralHeatBridge 1 τ l
      let p := (finRotate (l+1)).symm
      let β := ginibreAngularIncrementWeight q
      let A := ginibreCyclicCoordinateTransfer (k:=1) p β (1-β)
      let E := @ginibreProductExponential 1 J[l] _
      let S := ginibreCyclicTransferDomain (k:=1) (J:=J[l]) R
      let D := ((1-β)^(l+1)-(-β)^(l+1))^(1*1)
      let cH := ginibreUnitarySpectralHeatPeak 1 ((l+1:ℝ)*τ)/(D*(ginibreHeatGaussianPrefactor 1 τ)^(l+1))
      let μH := (Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin 1))).map ginibreClosedIncrements
      let μ := (ginibreFrameNormalizedTrueTangentMeasure 0 l W q).restrict (ginibreFrameClippingBox ε)
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 1)).restrict (ginibreScalarWishartTube d)
      ∃ (ξ : U[l]→R[l]) (v ψ : U[l]→ℝ) (hξ : ∀ y i,(ξ y i).IsHermitian),
        Measurable ξ ∧ Measurable v ∧ Measurable ψ ∧
        let γ (y : U[l]) (i : J[l]) := ginibreHermitianExponential (ξ y i) (hξ y i)
        let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
        let M (y : U[l]) := (ginibreAngularHeatCutoff b y:ℂ)*ginibreComplexAngularMultiplier (v y) (ψ y)
        Measurable γ ∧
        (∀ᵐ y ∂ω.restrict {y | ∀ i,ginibreAngularStepEnergy (y i)<b},ginibreOrderedFinProduct (γ y)=1) ∧
        Integrable M ω ∧
        ∃ F₀ : U[l]→ℂ, Continuous F₀ ∧ F₀.support⊆E '' S ∧
        (∀ x∈S,F₀ (E x)=(ginibreAngularHeatCutoff b (E (A x)):ℂ)*
          Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) ∧
        (∀ {Z : Type} [MeasurableSpace Z] (η₀ : Measure Z) [SFinite η₀],
          ∀ mark : Z×U[l]→ℂ, Measurable mark →
          Integrable (fun y : Z×U[l] ↦ ((cH:ℂ)*M y.2)*mark (y.1,γ y.2)) (η₀.prod ω) →
          Integrable (fun y : Z×U[l] ↦ F₀ y.2*mark y) (η₀.prod μH) ∧
          (∫ y : Z×U[l],F₀ y.2*mark y ∂η₀.prod μH)=
            ∫ y : Z×U[l],((cH:ℂ)*M y.2)*mark (y.1,γ y.2) ∂η₀.prod ω) ∧
        let B := ginibreNormalizeSchurMassField ∘ anchoredConeField ∘
          (ginibreFrameClosedAnchoredReadout (k:=0) (n:=l))
        (∀ a₀ : P[l]→G, Measurable a₀ →
          let Y (x : P[l]) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
          (∫⁻ x : P[l],ENNReal.ofReal ((ginibreRankOneGramMassDeviation (B x.1))^m)*
            ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegral a (fun _ ↦ a) W x.1 x.2.1 (Y x)‖
            ∂μ.prod (ν.prod (ω.withDensity w)))≤C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m)) ∧
        (∀ a₀ : (X[l]×R[l])×U[l]→G, Measurable a₀ →
          ∀ s : (X[l]×R[l])×U[l]→ℂ, Measurable s → (∀ x,‖s x‖≤1) →
          let F (x : (X[l]×R[l])×U[l]) :=
            (((ginibreRankOneGramMassDeviation (B x.1.1))^m:ℝ):ℂ)*
              ginibreCanonicalShiftedSchurIntegral a (fun _ ↦ a) W x.1.1 x.1.2
                (ginibreClosedHeightReadout (a₀ x) x.2)*s x
          Integrable (fun x ↦ F₀ x.2*F x) ((μ.prod ν).prod μH) ∧
          (∫⁻ x,‖F₀ x.2*F x‖ₑ ∂(μ.prod ν).prod μH)≤
            ‖(cH:ℂ)‖ₑ*(C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m))) := by
  obtain ⟨d₁,hd₁,Herr₀⟩ := exists_lintegral_ginibreScalarReference_normalized_error hδ hδ' 0 0
  obtain ⟨d₂,hd₂,Heq⟩ := exists_ae_ginibreRankOneRetainedCanonical_eq_scalar hδ hδ'
  obtain ⟨W₃,ε₃,η₃,C₃,hε₃,hη₃,hC₃,Hmarked⟩ := exists_ginibreRankOneRetainedMassMark_canonicalMoment hδ hδ' m
  obtain ⟨W₄,η₄,hη₄,Hmass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' 0
  let d := min d₁ d₂
  have hd : 0<d := lt_min hd₁ hd₂
  obtain ⟨R,b,T,D,B,Ht,Hw,_,hR,hRBound,hb,hT,hD,hB,hHt,hHw,_,Hdecoded⟩ :=
    exists_ginibreScalarDecodedAngularChart 1 (by omega) 2 le_rfl hδ hδ' (lt_min hd hRmax)
  let Aτ := 3/(2*δ)
  have hAτ : 0<Aτ := by unfold Aτ; positivity
  obtain ⟨W₁,ε₁,η₁,C₁,hε₁,hη₁,hC₁,Herr⟩ := Herr₀ hAτ hD hB.le hHt.le hHw.le (le_refl (0:ℝ))
  let σ := Real.sqrt (Fintype.card (GinibreHermitianComponent 1):ℝ)
  have hσ : 0≤σ := Real.sqrt_nonneg _
  let ε₀ := min (min ε₁ ε₃) (d/(1+σ))
  let η := min (min η₁ (T/Aτ)) (min (min η₃ η₄) 1)
  let Z := (ENNReal.ofReal B)^(1/2:ℝ)
  have hZ : Z≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  let C := C₃*Z^(1/2:ℝ)*(2*(C₁+Z))^(1/2:ℝ)
  have hC : C≠⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hC₃ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hZ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hC₁,hZ⟩)))
  refine ⟨max W₁ (max W₃ W₄),d,R,b,ε₀,η,C,hd,hR,hRBound.trans (min_le_right _ _),hb,
    lt_min (lt_min hε₁ hε₃) (by positivity),
    lt_min (lt_min hη₁ (div_pos hT hAτ)) (lt_min (lt_min hη₃ hη₄) zero_lt_one),hC,?_⟩
  intro l W hL hWidth hW hh ε hε hCut a ha q τ ω p β A E S D₀ cH μH μ ν
  have hq : q∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by unfold q; linarith only [ha]⟩
  have hWreal : 0<(W:ℝ) := by exact_mod_cast hW
  have hqpos : 0<1-q := hδ.trans_le ha
  have hτ : 0<τ := by unfold τ; positivity
  let h := (l+1:ℝ)/W
  have htA : (l+1:ℝ)*τ≤Aτ*h := by
    have hden : 2*δ≤2*(1-q) := by linarith only [ha]
    have hτW : τ≤Aτ/W := by
      have hdiv : (3:ℝ)/(2*(1-q))≤3/(2*δ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      have he : τ=(3/(2*(1-q)))/W := by unfold τ; rw [div_div]; congr 1; ring
      rw [he]
      exact div_le_div_of_nonneg_right hdiv hWreal.le
    exact (mul_le_mul_of_nonneg_left hτW (by positivity)).trans_eq (by unfold h; ring)
  have hTime : (l+1:ℝ)*τ≤T := htA.trans (by
    rw [mul_comm]
    exact (le_div_iff₀ hAτ).mp (hh.trans ((min_le_left _ _).trans (min_le_right _ _))))
  obtain ⟨ξ,v,ψ,hξ,hξm,hv,hψ,hAngle,hEnergy,hγ,hClose,hw₂,hHeight,hWind,hMI,_,_,hTest⟩ :=
    Hdecoded l (by omega) q hq W hWreal hTime
  let γ (x : U[l]) (i : J[l]) := ginibreHermitianExponential (ξ x i) (hξ x i)
  let M (y : U[l]) := (ginibreAngularHeatCutoff b y:ℂ)*ginibreComplexAngularMultiplier (v y) (ψ y)
  let U := @ginibreClosedIncrements G _ l
  let μU := Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin 1))
  have hU : Measurable U := measurable_ginibreClosedIncrements l
  let _ : IsProbabilityMeasure μU := by unfold μU; infer_instance
  let _ : IsProbabilityMeasure μH := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge 1 hτ l
  have hM : Measurable M :=
    (Complex.measurable_ofReal.comp (continuous_ginibreAngularHeatCutoff b).measurable).mul
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hv).add
        ((Complex.measurable_ofReal.comp hψ).const_mul Complex.I)))
  have hEx (y : U[l]) : E (ginibreCyclicCoordinateEncode (ξ y))=γ y :=
    ginibreProductExponential_encode_of_exp (ξ y) (hξ y) (γ y) (fun _ ↦ rfl)
  let Z₀ (x : J[l]×(Fin 1×Fin 1)→ℝ) := (ginibreAngularHeatCutoff b (E (A x)):ℂ)*
    Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))
  obtain ⟨F₀,hF₀,hSup,hOn,hProd⟩ := exists_integral_ginibreSignedChart_product μH ω E S Z₀ γ hγ
    (fun y ↦ (cH:ℂ)*M y) (hM.const_mul _) (hMI.const_mul _) (fun mark hm ↦ by
      obtain ⟨F,hF,hFS,hFA,hI⟩ := hTest mark hm
      refine ⟨F,hF,hFS,hFA,?_⟩
      have hLeft : (∫ x,F x ∂μH)=∫ x,F (U x) ∂μU := integral_map hU.aemeasurable hF.aestronglyMeasurable
      rw [hLeft]
      calc
        _ = (cH:ℂ)*(∫ y,M y*mark (E (ginibreCyclicCoordinateEncode (ξ y))) ∂ω) := hI
        _ = _ := by simp only [hEx,← integral_const_mul,mul_assoc])
  refine ⟨ξ,v,ψ,hξ,hξm,hv,hψ,hγ,hClose,hMI,F₀,hF₀,hSup,hOn,hProd,?_⟩
  intro B₀
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W 1) := isProbabilityMeasure_ginibreScaledWishartLaw_self 1 W
  obtain ⟨hMass₀,hMass₁⟩ := Hmass hL ((le_max_right _ _).trans ((le_max_right _ _).trans hWidth)) hW
    (hh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hq.1 hq.2
  let μ₀ := ginibreFrameNormalizedTrueTangentMeasure 0 l W q
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure
    (ne_of_gt ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le hMass₀)) hMass₁
  have hMoment (a₀ : P[l]→G) (ha₀ : Measurable a₀) :
      let Y (x : P[l]) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
      (∫⁻ x : P[l],ENNReal.ofReal ((ginibreRankOneGramMassDeviation (B₀ x.1))^m)*
        ENNReal.ofReal ‖ginibreCanonicalShiftedSchurIntegral a (fun _ ↦ a) W x.1 x.2.1 (Y x)‖
        ∂μ.prod (ν.prod (ω.withDensity (ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v))))≤
        C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m) := by
    intro Y
    let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
    let ν₁ := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 1)).restrict (ginibreScalarWishartTube d₁)
    let ζ := ν.prod (ω.withDensity w)
    let z : Fin 1→ℂ := fun _ ↦ a
    have hNormBound : σ*ε≤d₂ := by
      have he : ε≤d/(1+σ) := hCut.trans (min_le_right _ _)
      exact (show σ*ε≤d by linarith only [(le_div_iff₀ (by positivity : 0<1+σ)).mp he,hε.le]).trans (min_le_right _ _)
    have hNu : ν Set.univ≤1 := by unfold ν; rw [Measure.restrict_apply_univ]; exact prob_le_one
    have hMu : μ Set.univ≤1 := by unfold μ; rw [Measure.restrict_apply_univ]; exact prob_le_one
    have hw : Measurable w := measurable_ginibreAngularAbsoluteLikelihood _ _ (continuous_ginibreAngularHeatCutoff b).measurable hv
    have hw₀ : (ω.withDensity w) Set.univ≤Z := (ginibreScalarAngularAbsoluteMass_le ω prob_le_one w hw).trans
      (ENNReal.rpow_le_rpow hw₂ (by norm_num))
    let _ : IsFiniteMeasure (ω.withDensity w) := ⟨hw₀.trans_lt (lt_top_iff_ne_top.mpr hZ)⟩
    have hZeta : ζ Set.univ≤Z := by
      unfold ζ
      rw [← Set.univ_prod_univ,Measure.prod_prod]
      exact (mul_le_mul' hNu hw₀).trans_eq (one_mul _)
    have hFull : (μ.prod ζ) Set.univ≤Z := by
      rw [← Set.univ_prod_univ,Measure.prod_prod]
      exact (mul_le_mul' hMu hZeta).trans_eq (one_mul _)
    have hTube : ginibreScalarWishartTube (k:=0) (l:=l) d⊆ginibreScalarWishartTube d₁ :=
      fun ⦃_⦄ hx i ↦ (hx i).trans (min_le_left d₁ d₂)
    have hν : ν≤ν₁ := Measure.restrict_mono hTube le_rfl
    have hMeasY : Measurable Y := (measurable_ginibreClosedHeightReadout l).comp
      (ha₀.prodMk (hγ.comp measurable_snd.snd))
    have hEq := Heq (W:=W) hL a ha μ₀ ω hε.le hb (min_le_right d₁ d₂) hNormBound v ξ hξ
      (fun x i ↦ (hAngle x i).trans ((min_le_left d Rmax).trans (min_le_right d₁ d₂))) hClose a₀
    have ha₁ : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a]
    have hErr := Herr hL ((le_max_left _ _).trans hWidth) hW q hq.1 hq.2 ε hε
      (hCut.trans ((min_le_left _ _).trans (min_le_left _ _))) τ hτ
      (hh.trans ((min_le_left _ _).trans (min_le_left _ _))) htA a ha z (fun _ ↦ ha₁)
      0 le_rfl hd₁.le (fun _ ↦ by simp [z]) (by simp) b hb v hv ξ hξm hξ
      (fun x i ↦ (hAngle x i).trans ((min_le_left d Rmax).trans (min_le_left d₁ d₂))) hEnergy hγ hw₂ hClose hHeight hWind a₀
    have hErr' : (∫⁻ x : P[l],ENNReal.ofReal (‖ginibreRingClosedScalarNormalized a z x.1 x.2.1 (Y x)-1‖^2)
        ∂μ.prod ζ)≤C₁ := by
      refine (lintegral_mono' (Measure.prod_mono le_rfl (Measure.prod_mono hν le_rfl)) le_rfl).trans ?_
      refine (show _≤C₁*ENNReal.ofReal h by simpa only [h,z,Nat.zero_add,Nat.mul_one,pow_one] using hErr).trans ?_
      exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hh.trans ((min_le_right _ _).trans (min_le_right _ _))))
    have H := Hmarked hL ((le_max_left _ _).trans ((le_max_right _ _).trans hWidth)) hW hq.1 hq.2 hε
      (hCut.trans ((min_le_left _ _).trans (min_le_right _ _))) (hh.trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _)))) ζ a Prod.fst Y measurable_fst hMeasY hEq hErr'
    exact H.trans (mul_le_mul' (mul_le_mul'
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hZeta (by norm_num)))
      (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (add_le_add le_rfl hFull)) (by norm_num))) le_rfl)
  refine ⟨hMoment,?_⟩
  intro a₀ ha₀ s hs hBound F
  let T (x : P[l]) : (X[l]×R[l])×U[l] := ((x.1,x.2.1),γ x.2.2)
  have hT : Measurable T := (measurable_fst.prodMk measurable_snd.fst).prodMk
    (hγ.comp measurable_snd.snd)
  have hB₀ : Measurable B₀ := measurable_ginibreNormalizeSchurMassField.comp
    (measurable_anchoredSchurConeField.comp measurable_ginibreFrameClosedAnchoredReadout)
  have hV : Measurable (fun x : (X[l]×R[l])×U[l] ↦ ginibreCanonicalShiftedSchurIntegral
      a (fun _ ↦ a) W x.1.1 x.1.2 (ginibreClosedHeightReadout (a₀ x) x.2)) :=
    (measurable_ginibreCanonicalShiftedSchurIntegral a (fun _ ↦ a) W).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
        ((measurable_ginibreClosedHeightReadout l).comp (ha₀.prodMk measurable_snd))))
  have hF : Measurable F := ((Complex.measurable_ofReal.comp
    ((measurable_ginibreRankOneGramMassDeviation.comp (hB₀.comp measurable_fst.fst)).pow_const _)).mul hV).mul hs
  have hρ : (fun y ↦ ‖M y‖ₑ)=ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v := by
    funext y
    rw [← ofReal_norm]
    exact ofReal_norm_ginibreCutoffAngularMultiplier (ginibreAngularHeatCutoff b) v ψ y
      (ginibreAngularHeatCutoff_mem_Icc b y).1
  have hD : C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m)≠⊤ :=
    ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hL : (∫⁻ p : P[l],‖F (T p)‖ₑ ∂μ.prod
      (ν.prod (ω.withDensity (fun y ↦ ‖M y‖ₑ))))≤C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^m) := by
    rw [hρ]
    refine (lintegral_mono ?_).trans (hMoment (a₀∘T) (ha₀.comp hT))
    intro x
    have hPos : 0≤(ginibreRankOneGramMassDeviation (B₀ x.1))^m :=
      pow_nonneg (norm_nonneg _) _
    dsimp only [F,T,Function.comp_apply]
    rw [enorm_mul,enorm_mul,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hPos,← ofReal_norm]
    exact mul_le_of_le_one_right' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (hBound (T x)))
  let _ : IsFiniteMeasure μ := show IsFiniteMeasure (μ₀.restrict _) from inferInstance
  let _ : IsFiniteMeasure ν := show IsFiniteMeasure ((Measure.pi (fun _ : J[l] ↦
    ginibreScaledWishartLaw (W:ℝ) W 1)).restrict _) from inferInstance
  exact integrable_and_enorm_ginibreSignedMarkedChart_le μ ν ω μH M hM hMI γ hγ (cH:ℂ) F₀ hF₀.measurable F hF
    (hProd (μ.prod ν)) hD hL

end NHBandPoisson
