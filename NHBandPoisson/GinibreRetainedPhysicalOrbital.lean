module

public import NHBandPoisson.GinibreRetainedSchurDecodedEstimate
public import NHBandPoisson.GinibreRetainedAngularCutoffFactor
public import NHBandPoisson.GinibreRetainedMicroscopicParameters
public import NHBandPoisson.GinibreSpectralBridgeClosedSupport

/-! The retained signed Ginibre approximation expressed using the
physical ordinary angular factors and the microscopic spectral points. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "U[" k "," l "]" => (J[l]→G[k])
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

attribute [local irreducible] ginibreCanonicalShiftedSchurIntegral

set_option maxHeartbeats 15800000 in
theorem exists_ginibreRetainedPhysicalOrbitalEstimate {δ V θMax : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) (hθMax : 0<θMax) :
    ∃ (d ε₀ η θ CAngular CSource : ℝ) (W₀ : ℕ) (C : ℝ≥0∞),
      0<d ∧ 0<ε₀ ∧ 0<η ∧ 0<θ ∧ 0<CAngular ∧ 0<CSource ∧ C≠⊤ ∧
    ∀ {l n : ℕ}, 3≤l+1 →
      let W : ℕ := k+1+n
      let h := (l+1:ℝ)/W
      W₀≤W → h≤η →
      ∀ {ε : ℝ}, 0<ε → ε≤ε₀ →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ u : F[k]→ℂ, ‖u‖≤V →
      ∀ AFrame : Set X[k,l],
      let q := ‖a‖^2
      let z (i : F[k]) := crossoverMicroscopicTestPoint (l+1) W a (u i)
      let Z := Matrix.diagonal u
      let τ : ℝ := 3/(2*(W:ℝ)*(1-q))
      let t := (l+1:ℝ)*τ
      let β := ginibreAngularIncrementWeight q
      let D := ((1-β)^(l+1)-(-β)^(l+1))^((k+1)*(k+1))
      let cH := ginibreUnitarySpectralHeatPeak (k+1) t/
        (D*(ginibreHeatGaussianPrefactor (k+1) τ)^(l+1))
      let μ := ((ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict
        (ginibreFrameClippingBox (k:=k) (n:=l) ε)).restrict AFrame
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube (k:=k) (l:=l) d)
      let H := complexUnitaryHaar F[k]
      let μH := (Measure.pi (fun _ : Fin l ↦ H)).map ginibreClosedIncrements
      let μν := μ.prod ν
      let P := X[k,l]×(J[l]→M[k])
      let Ω := G[k]×(P×U[k,l])
      let ρ := H.prod (μν.prod μH)
      0<cH ∧ ∃ χ : G[k]×U[k,l]→ℝ, Measurable χ ∧ (∀ y,χ y∈Icc (0:ℝ) 1) ∧
      (∀ (U₀ : G[k]) (y : U[k,l]), ginibreOrderedFinProduct y=1 →
        ((∀ i,ginibreAngularStepEnergy (y i)<θ) → χ (U₀,y)=1) ∧
        (χ (U₀,y)≠0 → ∀ i,ginibreAngularStepEnergy (y i)<θMax)) ∧
      let f (x : Ω) :=
        let Y := ginibreClosedHeightReadout x.1 x.2.2
        (χ (x.1,x.2.2):ℂ)*ginibreRingOrdinaryAngularFactor W n q Y*
          Complex.exp (ginibreCenteredMicroscopicTrace a u W Y)*
          ginibreCanonicalShiftedSchurIntegral a z W x.2.1.1 x.2.1.2 Y
      let b : ℂ := Real.exp (-ginibreHilbertSchmidtSq Z)
      let w₀ (U₀ : G[k]) := Complex.exp (ginibreOrbitalTrace Z U₀)
      Integrable f ρ ∧
      ‖(∫ x,f x ∂ρ)/(cH:ℂ)-(∫ U₀,w₀ U₀ ∂H)*(((μν.real univ:ℝ):ℂ)*b)‖ₑ≤
        ENNReal.ofReal (Real.exp (2*(((k+1:ℕ):ℝ)^4)*V^2))*
          (C*(ENNReal.ofReal h)^(1/2:ℝ)+
            μν univ*‖b‖ₑ*(ENNReal.ofReal (3*CSource*Real.sqrt h)+
              ENNReal.ofReal (CAngular*(t+Real.sqrt h)))) := by
  have hqMax : 0≤1-δ := sub_nonneg.mpr hδ'
  have hqMax' : 1-δ<1 := sub_lt_self _ hδ
  obtain ⟨r,hr,Hcut⟩ := exists_ginibreRetainedAngularCutoff_factor (k+1) (Nat.succ_pos _) hqMax hqMax'
  obtain ⟨s,hs,Hstep⟩ :=
    exists_ginibreProductExponential_cyclicTransfer_stepEnergy_lt (k+1) (Nat.succ_pos _) hθMax
  let B := ((k+1:ℕ):ℝ)*V^2
  have hB : 0≤B := by unfold B; positivity
  obtain ⟨d,ε₀,η,b₀,R,CAngular,_,CSource,W₀,C,hd,hε₀,hη,hb₀,hR,hRMax,hCAngular,_,hCSource,hC,Hcore⟩ :=
    exists_lintegral_ginibreRetainedSchurDecodedFlatEstimate (R₂:=B) hδ hδ' k hV hB hV (lt_min hr hs)
  obtain ⟨θ,hθ,Hcut'⟩ := Hcut hR (hRMax.trans (min_le_left _ _)) hb₀
  obtain ⟨W₁,HWide⟩ := exists_ginibreRetainedMicroscopicParameters hδ hd hV (k+1)
  refine ⟨d,ε₀,η,θ,CAngular,CSource,max W₀ W₁,C,hd,hε₀,hη,hθ,hCAngular,hCSource,hC,?_⟩
  intro l n hL W h hW hh ε hε hε' a ha u hu AFrame q z Z τ t β D cH μ ν H μH μν P Ω ρ
  have hWpos : 0<W := by unfold W; omega
  have hq : 0≤q := sq_nonneg _
  have hq' : q≤1-δ := by change ‖a‖^2≤1-δ; linarith only [ha]
  let N : ℝ := (l+1:ℝ)*W
  let σ := (Real.sqrt N)⁻¹
  let r := σ*V
  have hMic := HWide (L:=l+1) (by omega) ((le_max_right _ _).trans hW) hWpos a ha u hu
  simp only [Nat.cast_succ] at hMic
  obtain ⟨hr₀,hrd,hz,hShift,hrEq,hσ,hDiag,hEnergy,hZ⟩ := hMic
  change ((l+1:ℝ)*W)*∑ j,‖z j-a‖^2=ginibreHilbertSchmidtSq Z at hEnergy
  have hRad : (l+1:ℝ)*r≤V*Real.sqrt h := le_of_eq hrEq
  have hBoundZ : ginibreHilbertSchmidtSq Z≤B := by
    simpa only [B,Z,Nat.cast_succ] using hZ
  have hZ₀ : N*∑ j,‖z j-a‖^2≤B := hEnergy.le.trans hBoundZ
  obtain ⟨ξ,v,ψ,hHerm,_,_,_,_,_,_,_,_,hcH,_,F₀,hF₀,hF₀S,hF₀On,_,_,_,HOrb⟩ :=
    Hcore hL ((le_max_left _ _).trans hW) hWpos hq hq' hε hε' hh a ha z hz hr₀ hrd hShift hRad hZ₀ AFrame
  obtain ⟨χ,hχ,hχI,hCutEq⟩ :=
    Hcut' l n hL q ⟨hq,hq'⟩ F₀ hF₀ hF₀S hF₀On
  refine ⟨hcH,χ,hχ,hχI,?_,?_⟩
  · intro U₀ y hY
    refine ⟨(hCutEq U₀ y hY).2.1,?_⟩
    intro hχ₀
    obtain ⟨x,hx,rfl⟩ := (hCutEq U₀ y hY).2.2 hχ₀
    exact Hstep (hRMax.trans (min_le_right _ _)) x hx
  · dsimp only
    let μ₀ := Measure.pi (fun _ : Fin l ↦ H)
    have hCloseMap : Measurable (@ginibreClosedIncrements G[k] _ l) := measurable_ginibreClosedIncrements l
    let _ : IsProbabilityMeasure μ₀ := by unfold μ₀ H; infer_instance
    let _ : IsProbabilityMeasure μH := (Measure.isProbabilityMeasure_map_iff hCloseMap.aemeasurable).mpr
      (inferInstanceAs (IsProbabilityMeasure μ₀))
    have hm := measurable_ginibreOrderedFinProduct (G:=G[k]) (l+1)
    have hμH : ∀ᵐ y ∂μH,ginibreOrderedFinProduct y=1 :=
      (ae_map_iff hCloseMap.aemeasurable (measurableSet_eq_fun hm measurable_const)).2
        (ae_of_all _ ginibreOrderedFinProduct_closedIncrements)
    have hP : ∀ᵐ x : P×U[k,l] ∂μν.prod μH,ginibreOrderedFinProduct x.2=1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm.comp measurable_snd) measurable_const)).2
        (ae_of_all _ fun _ ↦ hμH)
    let _ : IsFiniteMeasure μ := by
      unfold μ
      let ν₀ := ginibreFrameNormalizedTrueTangentMeasure k l W q
      have hν₀ : ν₀ univ ≤ 1 := by
        unfold ν₀ ginibreFrameNormalizedTrueTangentMeasure
        rw [Measure.smul_apply,smul_eq_mul]
        let b := ginibreFrameTrueTangentMeasure k l W q univ
        change b⁻¹*b≤1
        by_cases hb : b=0
        · simp [hb]
        by_cases hb' : b=⊤
        · simp [hb']
        · rw [ENNReal.inv_mul_cancel hb hb']
      let _ : IsFiniteMeasure ν₀ := ⟨hν₀.trans_lt ENNReal.one_lt_top⟩
      infer_instance
    let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
      isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
    let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
    let _ : IsFiniteMeasure μν := by unfold μν; infer_instance
    have hΩ : ∀ᵐ y : Ω ∂ρ,ginibreOrderedFinProduct y.2.2=1 :=
      (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun (hm.comp (measurable_snd.comp measurable_snd)) measurable_const)).2
        (ae_of_all _ fun _ ↦ hP)
    obtain ⟨_,hI,hError⟩ := HOrb u hu Z σ hσ hBoundZ hDiag
    have hEq (y : Ω) (hy : ginibreOrderedFinProduct y.2.2=1) :
        F₀ y.2.2*Complex.exp (ginibreCenteredMicroscopicTrace a u W
          (ginibreClosedHeightReadout y.1 y.2.2))*ginibreCanonicalShiftedSchurIntegral a z W
            y.2.1.1 y.2.1.2 (ginibreClosedHeightReadout y.1 y.2.2) =
        (χ (y.1,y.2.2):ℂ)*ginibreRingOrdinaryAngularFactor W n q (ginibreClosedHeightReadout y.1 y.2.2)*
          Complex.exp (ginibreCenteredMicroscopicTrace a u W (ginibreClosedHeightReadout y.1 y.2.2))*
          ginibreCanonicalShiftedSchurIntegral a z W y.2.1.1 y.2.1.2
            (ginibreClosedHeightReadout y.1 y.2.2) := by
      rw [(hCutEq y.1 y.2.2 hy).1]
    have hAe := hΩ.mono hEq
    refine ⟨hI.congr hAe,?_⟩
    rw [← integral_congr_ae hAe]
    rw [← hEnergy]
    exact hError

end NHBandPoisson
