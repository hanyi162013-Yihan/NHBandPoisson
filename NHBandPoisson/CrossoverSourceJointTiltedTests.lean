module

public import NHBandPoisson.CrossoverSourceJointWeightedTests
public import NHBandPoisson.CrossoverSourcePositiveTiltedPathLaw

/-! Joint tests of a positive likelihood and a complex angular likelihood
retain the positive mass and the angular pressure in the unnormalized limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

set_option maxHeartbeats 7500000 in
theorem tendsto_integral_crossoverSource_jointTiltedTests
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Ω₁ Ω₂ : ℕ→Type*} [∀ n,MeasurableSpace (Ω₁ n)] [∀ n,MeasurableSpace (Ω₂ n)]
    (μ : ∀ n,Measure (Ω₁ n)) (μ₀ : Measure X)
    (p : ∀ n,Ω₁ n→X) (hp : ∀ n,Measurable (p n))
    (v : ∀ n,Ω₁ n→ℝ) (hv : ∀ n,Measurable (v n)) (hv₀ : ∀ n x,0≤v n x)
    (v₀ : X→ℝ) (hvLim : Measurable v₀) (hvLim₀ : ∀ x,0≤v₀ x)
    (hV₀ : Integrable v₀ μ₀) (hPos : 0<∫ x,v₀ x ∂μ₀)
    (hV : ∀ᶠ n in atTop,Integrable (v n) (μ n) ∧ 0<∫ x,v n x ∂μ n)
    {a : ℝ} (hMass : Tendsto (fun n ↦ ∫ x,v n x ∂μ n) atTop (𝓝 (a*(∫ x,v₀ x ∂μ₀))))
    (hPosTests : ∀ g : X→ᵇℂ,Tendsto
      (fun n ↦ (∫ x,(v n x:ℂ)*g (p n x) ∂μ n)/((∫ x,v n x ∂μ n:ℝ):ℂ)) atTop
      (𝓝 ((∫ x,(v₀ x:ℂ)*g x ∂μ₀)/((∫ x,v₀ x ∂μ₀:ℝ):ℂ))))
    (ν : ∀ n,Measure (Ω₂ n)) (ν₀ : Measure Y)
    (q : ∀ n,Ω₂ n→Y) (hq : ∀ n,Measurable (q n))
    (w : ∀ n,Ω₂ n→ℂ) (hw : ∀ n,Measurable (w n))
    (w₀ : Y→ℂ) (hw₀ : Measurable w₀) (hW₀ : Integrable w₀ ν₀)
    {C : ℝ} (hC : 0≤C)
    (hW : ∀ᶠ n in atTop,Integrable (w n) (ν n) ∧ (∫ y,‖w n y‖ ∂ν n)≤C)
    (hTight : ∀ ε>0,∃ K : Set Y,IsCompact K ∧
      ∀ᶠ n in atTop,(∫ y in (q n) ⁻¹' Kᶜ,‖w n y‖ ∂ν n)≤ε)
    (hAngTests : ∀ g : Y→ᵇℂ,Tendsto (fun n ↦ ∫ y,w n y*g (q n y) ∂ν n) atTop
      (𝓝 (∫ y,w₀ y*g y ∂ν₀)))
    (f : (X×Y)→ᵇℂ) :
    Tendsto (fun n ↦ ∫ x,(v n x:ℂ)*(∫ y,w n y*f (p n x,q n y) ∂ν n) ∂μ n) atTop
      (𝓝 ((a:ℂ)*(∫ x,(v₀ x:ℂ)*(∫ y,w₀ y*f (x,y) ∂ν₀) ∂μ₀))) := by
  obtain ⟨P,P₀,hP,hP₀,hPLim⟩ := exists_tendsto_crossoverSourcePositive_tiltedPathLaw
    μ p hp v hv hv₀ hV μ₀ v₀ hvLim hvLim₀ hV₀ hPos hPosTests
  let J n (x : X) := ∫ y,w n y*f (x,q n y) ∂ν n
  let J₀ (x : X) := ∫ y,w₀ y*f (x,y) ∂ν₀
  let m := ∫ x,v₀ x ∂μ₀
  have hm : (m:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hPos.ne'
  have hJ₀ : Measurable J₀ :=
    (continuous_crossoverSource_weightedSlice ν₀ id measurable_id w₀ hw₀ hW₀ f).measurable
  have hLim : Tendsto (fun n ↦ ∫ x,J n x ∂(P n:Measure X)) atTop
      (𝓝 (∫ x,J₀ x ∂(P₀:Measure X))) :=
    tendsto_integral_crossoverSource_jointWeightedTests hPLim ν ν₀ q hq w hw w₀ hw₀ hW₀
      hC hW hTight hAngTests f
  rw [hP₀ J₀ hJ₀] at hLim
  have hMC := Complex.continuous_ofReal.continuousAt.tendsto.comp hMass
  have h := hMC.mul hLim
  have hEq : ((a*m:ℝ):ℂ)*((∫ x,(v₀ x:ℂ)*J₀ x ∂μ₀)/(m:ℂ))=
      (a:ℂ)*(∫ x,(v₀ x:ℂ)*J₀ x ∂μ₀) := by
    rw [Complex.ofReal_mul]
    field_simp
  change Tendsto (fun n ↦ ((∫ x,v n x ∂μ n:ℝ):ℂ)*(∫ x,J n x ∂(P n:Measure X))) atTop
    (𝓝 (((a*m:ℝ):ℂ)*((∫ x,(v₀ x:ℂ)*J₀ x ∂μ₀)/(m:ℂ)))) at h
  rw [hEq] at h
  apply h.congr'
  filter_upwards [hP,hV,hW] with n hn hnV hnW
  have hJ : Measurable (J n) :=
    (continuous_crossoverSource_weightedSlice (ν n) (q n) (hq n) (w n) (hw n) hnW.1 f).measurable
  rw [hn (J n) hJ]
  have hMn : ((∫ x,v n x ∂μ n:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hnV.2.ne'
  change ((∫ x,v n x ∂μ n:ℝ):ℂ)*
    ((∫ x,(v n x:ℂ)*J n (p n x) ∂μ n)/((∫ x,v n x ∂μ n:ℝ):ℂ))=_
  field_simp
  rfl

end NHBandPoisson
