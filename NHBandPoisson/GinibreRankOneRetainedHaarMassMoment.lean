module

public import NHBandPoisson.GinibreRankOneDecodedMassMoment
public import NHBandPoisson.GinibreMarkedHaarAngularEstimate
public import NHBandPoisson.GinibreRetainedPrefactorCancellation

/-! In dense units the actual retained rank-one Haar integral obeys
the block-mass moment estimate with its physical angular cutoff. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent 1→RingIncrements (l+1)
local notation "R[" l "]" => J[l]→Matrix (Fin 1) (Fin 1) ℂ
local notation "U[" l "]" => J[l]→ComplexUnitary (Fin 1)
local notation "G" => ComplexUnitary (Fin 1)
local notation "Ω[" l "]" => (X[l]×R[l])×U[l]

attribute [local irreducible] ginibreCanonicalShiftedSchurIntegral

set_option maxHeartbeats 12500000 in
theorem exists_ginibreRankOneRetainedHaarMassMoment {δ Θ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hΘ : 0<Θ) (m : ℕ) :
    ∃ (W₀ : ℕ) (d ε₀ η θ : ℝ) (C : ℝ≥0∞),0<d ∧ 0<ε₀ ∧ 0<η ∧ 0<θ ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 →
      let W : ℕ := 1+n
      let h := (l+1:ℝ)/W
      W₀≤W → h≤η →
      ∀ {ε : ℝ},0<ε → ε≤ε₀ → ∀ a : ℂ,δ≤1-‖a‖^2 → ∀ AFrame : Set X[l],
      let q := ‖a‖^2
      let P := ginibrePositiveFramePartition (k:=1) (n:=l) W q
      let V := ginibreFlatPositiveFrameGaussianVolume 1 (l+1) W
      let U := (ginibreFlatCompactNormalization (l+1) 1 n).re
      let Δ := ginibreTangentFourierDeterminant l q
      let μ := ((ginibreFrameNormalizedTrueTangentMeasure 0 l W q).restrict (ginibreFrameClippingBox ε)).restrict AFrame
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 1)).restrict (ginibreScalarWishartTube d)
      let H := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin 1))
      let B := ginibreNormalizeSchurMassField ∘ anchoredConeField ∘
        (ginibreFrameClosedAnchoredReadout (k:=0) (n:=l))
      P≠⊤ ∧ 0<V ∧ 0<U ∧ ∃ c : U[l]→ℝ, Measurable c ∧ (∀ Y,c Y∈Icc (0:ℝ) 1) ∧
        (∀ Y∉ginibreAngularFieldFailure θ,c Y=1) ∧ (∀ Y∈ginibreAngularFieldFailure Θ,c Y=0) ∧
        let f (x : Ω[l]) := (c x.2:ℂ)*ginibreRingOrdinaryAngularFactor W n q x.2*
          (ginibreCanonicalShiftedSchurIntegral a (fun _ ↦ a) W x.1.1 x.1.2 x.2*
          (((ginibreRankOneGramMassDeviation (B x.1.1))^m:ℝ):ℂ))
        Integrable f ((μ.prod ν).prod H) ∧
        ‖(((P.toReal/V)*(1/U)*Δ:ℝ):ℂ)‖ₑ*(∫⁻ x,‖f x‖ₑ ∂(μ.prod ν).prod H)≤
          C*ENNReal.ofReal ((Real.sqrt h)^m) := by
  have hqMax : 0≤1-δ := sub_nonneg.mpr hδ'
  obtain ⟨r,hr,Hcut⟩ :=
    exists_ginibreRetainedAngularCutoff_factor 1 (by decide) hqMax (sub_lt_self _ hδ)
  obtain ⟨s,hs,Hstep⟩ := exists_ginibreProductExponential_cyclicTransfer_stepEnergy_lt 1 (by decide) hΘ
  obtain ⟨W₀,d,R,b,ε₀,η,C,hd,hR,hRS,hb,hε₀,hη,hC,Hmarked⟩ :=
    exists_ginibreRankOneDecodedMassMoment hδ hδ' (lt_min hr hs) m
  obtain ⟨θ,hθ,Hcut'⟩ := Hcut hR (hRS.trans (min_le_left _ _)) hb
  obtain ⟨W₁,η₁,C₁,hη₁,hC₁,Hpref⟩ := exists_ginibreRetainedPrefactor_relative_error_le hδ hδ' 0
  let K := ENNReal.ofReal (1+C₁)
  refine ⟨max W₀ W₁,d,ε₀,min η (min η₁ 1),θ,K*C,hd,hε₀,lt_min hη (lt_min hη₁ zero_lt_one),
    hθ,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,?_⟩
  intro l n hL W h hWide hh ε hε hε' a ha AFrame q P V U Δ μ ν H B
  have hW : 0<W := by unfold W; omega
  have hq : q∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by unfold q; linarith only [ha]⟩
  obtain ⟨ξ,v,ψ,hξ,hξm,hvm,hψm,hγ,hClose,hMI,F₀,hF₀,hSupp,hOn,hSigned,_,Hbound⟩ :=
    Hmarked hL ((le_max_left _ _).trans hWide) hW (hh.trans (min_le_left _ _)) hε hε' a ha
  obtain ⟨χ,hχ,hχ01,hFactor⟩ := Hcut' l n hL q hq F₀ hF₀ hSupp hOn
  have hCut (a₀ : G) (y : U[l]) (hy : ginibreOrderedFinProduct y=1) :
      ((∀ i,ginibreAngularStepEnergy (y i)<θ) → χ (a₀,y)=1) ∧
      (χ (a₀,y)≠0 → ∀ i,ginibreAngularStepEnergy (y i)<Θ) := by
    refine ⟨(hFactor a₀ y hy).2.1,?_⟩
    intro hz
    obtain ⟨x,hx,rfl⟩ := (hFactor a₀ y hy).2.2 hz
    exact Hstep (hRS.trans (min_le_right _ _)) x hx
  let c (u : U[l]) := χ (u 0,ginibreCyclicHeightIncrements u)
  obtain ⟨hc,hc01,hcGood,hcBad,_⟩ := ginibreRetainedCutoff_haar_pullback χ hχ hχ01 hCut
  let μ₀ := (ginibreFrameNormalizedTrueTangentMeasure 0 l W q).restrict (ginibreFrameClippingBox ε)
  let μH := (Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin 1))).map ginibreClosedIncrements
  let τ := 3/(2*(W:ℝ)*(1-q))
  let β := ginibreAngularIncrementWeight q
  let D₀ := ((1-β)^(l+1)-(-β)^(l+1))^(1*1)
  let cH := ginibreUnitarySpectralHeatPeak 1 ((l+1:ℝ)*τ)/(D₀*(ginibreHeatGaussianPrefactor 1 τ)^(l+1))
  let D := ‖(cH:ℂ)‖ₑ*(C*ENNReal.ofReal ((Real.sqrt h)^m))
  have hD : D≠⊤ := ENNReal.mul_ne_top enorm_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W 1) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self 1 W
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hμMass : (ginibreFrameNormalizedTrueTangentMeasure 0 l W q) univ≤1 := by
    unfold ginibreFrameNormalizedTrueTangentMeasure
    rw [Measure.smul_apply,smul_eq_mul]
    let z := ginibreFrameTrueTangentMeasure 0 l W q univ
    change z⁻¹*z≤1
    by_cases hz : z=0
    · simp [hz]
    by_cases hz' : z=⊤
    · simp [hz']
    · rw [ENNReal.inv_mul_cancel hz hz']
  let _ : IsFiniteMeasure (ginibreFrameNormalizedTrueTangentMeasure 0 l W q) :=
    ⟨hμMass.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure μH := (Measure.isProbabilityMeasure_map_iff
    (measurable_ginibreClosedIncrements l).aemeasurable).mpr inferInstance
  let f (x : Ω[l]) := ginibreCanonicalShiftedSchurIntegral a (fun _ ↦ a) W x.1.1 x.1.2 x.2*
    (((ginibreRankOneGramMassDeviation (B x.1.1))^m:ℝ):ℂ)
  have hB : Measurable B := measurable_ginibreNormalizeSchurMassField.comp
    (measurable_anchoredSchurConeField.comp measurable_ginibreFrameClosedAnchoredReadout)
  have hf : Measurable f := ((measurable_ginibreCanonicalShiftedSchurIntegral a (fun _ ↦ a) W).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
    (Complex.measurable_ofReal.comp ((measurable_ginibreRankOneGramMassDeviation.comp
      (hB.comp measurable_fst.fst)).pow_const m))
  have hSlices (a₀ : G) : (∫⁻ p : Ω[l],‖F₀ p.2*f (p.1,ginibreClosedHeightReadout a₀ p.2)‖ₑ
      ∂(μ.prod ν).prod μH)≤D := by
    have H := (Hbound (fun _ ↦ a₀) measurable_const (fun _ ↦ 1) measurable_const (fun _ ↦ by simp)).2
    have hM : (μ.prod ν).prod μH≤(μ₀.prod ν).prod μH :=
      Measure.prod_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) le_rfl
    refine (lintegral_mono' hM le_rfl).trans ?_
    simpa only [f,mul_one,mul_comm (ginibreCanonicalShiftedSchurIntegral a (fun _ ↦ a) _ _ _ _)] using H
  obtain ⟨hInt,hAbs⟩ := integrable_and_lintegral_enorm_ginibreMarkedHaarAngular_le (μ.prod ν)
    W n q χ hχ F₀ hF₀.measurable f hf (fun a₀ y hy ↦ (hFactor a₀ y hy).1) hD hSlices
  obtain ⟨hP,hV,hU,hPref⟩ := Hpref l W hL ((le_max_right _ _).trans hWide) hq.1 hq.2
    (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hWn : W-1=n := by unfold W; omega
  rw [hWn] at hU hPref
  let α := (P.toReal/V)*(cH/U)*Δ
  have hα : |α-1|≤C₁*h := by simpa only [α,cH,τ,β,D₀,Δ,h,W,Nat.zero_add,Nat.one_mul,pow_one] using hPref
  have hα' : |α|≤1+C₁ := by
    calc
      |α| = |(α-1)+1| := by rw [sub_add_cancel]
      _ ≤ |α-1|+1 := by simpa only [abs_one] using abs_add_le (α-1) 1
      _ ≤ 1+C₁ := by
        rw [add_comm 1 C₁]
        exact add_le_add (hα.trans (mul_le_of_le_one_right hC₁.le (hh.trans ((min_le_right _ _).trans
          (min_le_right _ _))))) le_rfl
  let e := (P.toReal/V)*(1/U)*Δ
  have hE : ‖(e:ℂ)‖ₑ*‖(cH:ℂ)‖ₑ≤K := by
    rw [← enorm_mul,← Complex.ofReal_mul,show e*cH=α from by unfold e α; ring,
      ← ofReal_norm,Complex.norm_real,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal hα'
  refine ⟨hP,hV,hU,c,hc,hc01,hcGood,hcBad,hInt,?_⟩
  exact (mul_le_mul' le_rfl hAbs).trans (by
    change ‖(e:ℂ)‖ₑ*(‖(cH:ℂ)‖ₑ*(C*ENNReal.ofReal ((Real.sqrt h)^m)))≤_
    rw [← mul_assoc,mul_assoc K C]
    exact mul_le_mul' hE le_rfl)

end NHBandPoisson
