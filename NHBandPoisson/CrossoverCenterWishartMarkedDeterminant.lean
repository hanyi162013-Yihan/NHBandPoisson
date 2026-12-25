module

public import NHBandPoisson.CrossoverCenterIndependentRadialReplacement
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The unnormalized Wishart determinant factor can be included in
the bounded marked integral of the actual physical border. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Rad[" k "," l "]" => J[l]→M[k]

set_option maxHeartbeats 7200000 in
theorem tendsto_integral_crossoverCenterPhysicalDeterminant_wishartWeight
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n)) [∀ n,SFinite (ν n)]
    {B : ℝ≥0∞} (hB : B≠⊤) (hMass : ∀ᶠ n in atTop,ν n univ≤B)
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (hW : ∀ n,0<W n) (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (u₀ : G[k]) (D A : M[k]) (Z : ∀ n,Ω n→V[k,l n]) (hZ : ∀ n,Measurable (Z n))
    (S : ℕ→ℝ) (hS : Tendsto S atTop (𝓝 0)) (hS₀ : ∀ n,0≤S n)
    (w : ∀ n,Ω n×U[k,l n]→ℂ) (hw : ∀ n,Measurable (w n))
    {C : ℝ} (hC : 0≤C) (hWb : ∀ᶠ n in atTop,∀ z,‖w n z‖≤C)
    (f : ℂ→ᵇℂ) (hf : UniformContinuous f) {c : ℂ} :
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let μ n := (ν n).prod (Q n)
    let ρ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
    let μ' n := ((ν n).prod (ρ n)).prod (Q n)
    let γ n (ω : Ω n) := crossoverCompactDecodedChartIncrements (Z n ω)
    let F₂ n (z : Ω n×U[k,l n]) := crossoverCenterPhysicalSampledDeterminant z.2 u₀ (γ n z.1) (W n) D A
    let F₁ n (z : (Ω n×Rad[k,l n])×U[k,l n]) := crossoverCenterPhysicalBorderDeterminant z.2
      (ginibreClosedHeightReadout u₀ (γ n z.1.1)) z.1.2 (W n) D A
    let p n (z : (Ω n×Rad[k,l n])×U[k,l n]) : Ω n×U[k,l n] := (z.1.1,z.2)
    Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
      (fun z : Ω n×U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0) →
    (∀ n,Measurable (F₂ n)) →
    Tendsto (fun n ↦ ∫ z,w n z*f (F₂ n z) ∂μ n) atTop (𝓝 c) →
    Tendsto (fun n ↦ ∫ z,(crossoverCenterWishartFieldDetPower (k+1) z.1.2).toReal •
      (w n (p n z)*f (F₁ n z)) ∂μ' n) atTop (𝓝 c) := by
  intro Q μ ρ μ' γ F₂ F₁ p hChart hF₂ hMain
  let d n := crossoverCenterWishartFieldDetPower (J:=J[l n]) (k:=k+1) (k+1)
  let a n := ∫⁻ R,d n R ∂ρ n
  let ρ' n := crossoverCenterWishartRadialTilt k (l n) (W n)
  let σ n := ((ν n).prod (ρ' n)).prod (Q n)
  obtain ⟨hNorm,T,hT₀,hT,hTube⟩ := exists_tendsto_crossoverCenterWishartRadialTilt_tube k l W hW hWidth hTime
  let : ∀ n,IsProbabilityMeasure (ρ' n) := fun n ↦ isProbabilityMeasure_crossoverCenterWishartRadialTilt k (l n) (W n)
  let : ∀ n,IsFiniteMeasure (Q n) := fun n ↦
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (W n)
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hDet : Tendsto (fun n ↦ ∫ z,w n (p n z)*f (F₁ n z) ∂σ n) atTop (𝓝 c) :=
    tendsto_integral_crossoverCenterPhysicalDeterminant_independentRadial ν hB hMass
      k l W hl hSize hW hWidth hτ hTime u₀ D A Z hZ ρ' S T hS hT hS₀ hT₀ hTube
      w hw hC hWb f hf hChart hF₂ hMain
  have hCoeff : Tendsto (fun n ↦ ((a n).toReal:ℂ)) atTop (𝓝 1) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hNorm)
    simpa only [Function.comp_def,ENNReal.toReal_one,Complex.ofReal_one] using h
  have hLim := hCoeff.mul hDet
  rw [one_mul] at hLim
  refine hLim.congr' ?_
  filter_upwards [hNorm.eventually_const_lt (by simp : (0:ℝ≥0∞)<1),
    hNorm.eventually_lt_const (by simp : (1:ℝ≥0∞)<⊤)] with n hPos hFin
  have hRho : a n • ρ' n=(ρ n).withDensity (d n) := by
    change a n • (if 0<a n ∧ a n<⊤ then (a n)⁻¹ • (ρ n).withDensity (d n) else ρ n)=_
    rw [ite_eq_left ⟨hPos,hFin⟩,smul_smul,ENNReal.mul_inv_cancel hPos.ne' hFin.ne,one_smul]
  let h (z : (Ω n×Rad[k,l n])×U[k,l n]) := d n z.1.2
  have hd : Measurable (d n) := measurable_crossoverCenterWishartFieldDetPower _
  have hh : Measurable h := hd.comp (measurable_snd.comp measurable_fst)
  have hFin' (z : (Ω n×Rad[k,l n])×U[k,l n]) : h z≠⊤ :=
    ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  have hMeasure : a n • σ n=(μ' n).withDensity h := by
    unfold σ μ' h
    rw [← Measure.prod_smul_left,← Measure.prod_smul_right, hRho,prod_withDensity_right hd]
    have hd' : Measurable (fun z : Ω n×Rad[k,l n] ↦ d n z.2) := hd.comp measurable_snd
    exact prod_withDensity_left hd' 
  let test (z : (Ω n×Rad[k,l n])×U[k,l n]) := w n (p n z)*f (F₁ n z)
  change ((a n).toReal:ℂ)*(∫ z,test z ∂σ n)=∫ z,(h z).toReal • test z ∂μ' n
  rw [← integral_withDensity_eq_integral_toReal_smul hh (.of_forall fun z ↦ (hFin' z).lt_top),← hMeasure,
    integral_smul_measure,Complex.real_smul]

end NHBandPoisson
