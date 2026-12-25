module

public import NHBandPoisson.GinibreCanonicalSchurSignedEstimate
public import NHBandPoisson.GinibreDecodedMicroscopicWeight
public import NHBandPoisson.GinibreSignedChartAbsoluteMoment

/-! Transfer the marked determinant estimate from the normalized heat
reference to the original retained signed angular integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "R" => (J→M)
local notation "U" => (J→G)

attribute [local irreducible] ginibreCanonicalShiftedSchurIntegral ginibreClosedHeightReadout

set_option maxHeartbeats 7200000 in
theorem integrable_and_enorm_ginibreMicroscopicSchurTransport_sub_le
    (μ : Measure X) (ν : Measure R) (ω μH : Measure U)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure ω]
    (b : ℝ) (u ψ : U→ℝ) (hu : Measurable u) (hψ : Measurable ψ)
    (γ : U→U) (hγ : Measurable γ) (r : U→ℂ) (hr : Measurable r)
    (U₀ : G) (a : ℂ) (z : F→ℂ) (W : ℝ)
    (F₀ : U→ℂ) (hF₀ : Measurable F₀) {cH : ℝ} (hH : 0<cH) (c : ℂ) {D : ℝ≥0∞} (hD : D≠⊤) :
    let m (v : U) := (ginibreAngularHeatCutoff b v:ℂ)*ginibreComplexAngularMultiplier (u v) (ψ v)
    let m' (v : U) := m v*Complex.exp (r (γ v))
    let u' (v : U) := u v+(r (γ v)).re
    let ψ' (v : U) := ψ v+(r (γ v)).im
    let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) u'
    let μν := μ.prod ν
    let K (p : (X×R)×U) := ginibreCanonicalShiftedSchurIntegral a z W p.1.1 p.1.2
      (ginibreClosedHeightReadout U₀ p.2)
    let f (p : (X×R)×U) := Complex.exp (r p.2)*K p
    (∀ v,m' v=(ginibreAngularHeatCutoff b v:ℂ)*ginibreComplexAngularMultiplier (u' v) (ψ' v)) →
    Integrable m' ω →
    (∫⁻ x : X×R×U,
      ‖ginibreCanonicalShiftedSchurIntegral a z W x.1 x.2.1
        (ginibreClosedHeightReadout U₀ (γ x.2.2))-c‖ₑ
        ∂μ.prod (ν.prod (ω.withDensity w)))≤D →
    (∀ mark : (X×R)×U→ℂ, Measurable mark →
      Integrable (fun y : (X×R)×U ↦ m y.2*mark (y.1,γ y.2)) (μν.prod ω) →
      Integrable (fun y : (X×R)×U ↦ F₀ y.2*mark y) (μν.prod μH) ∧
      (∫ y : (X×R)×U,F₀ y.2*mark y ∂μν.prod μH)=
        (cH:ℂ)*(∫ y : (X×R)×U,m y.2*mark (y.1,γ y.2) ∂μν.prod ω)) →
    Integrable (fun y : (X×R)×U ↦ F₀ y.2*f y) (μν.prod μH) ∧
    (∫⁻ y : (X×R)×U,‖F₀ y.2*f y‖ₑ ∂μν.prod μH)≤
      ‖(cH:ℂ)‖ₑ*(D+μν univ*‖c‖ₑ*(∫⁻ y,‖m' y‖ₑ ∂ω)) ∧
    ‖(∫ y : (X×R)×U,F₀ y.2*f y ∂μν.prod μH)/(cH:ℂ)-
      ((μν.real univ:ℝ):ℂ)*c‖ₑ ≤
      D+μν univ*‖c‖ₑ*(∫⁻ y,‖m' y-1‖ₑ ∂ω) := by
  intro m m' u' ψ' w μν K f hEq hMI hDet H
  let m₀ (v : U) := (ginibreAngularHeatCutoff b v:ℂ)*ginibreComplexAngularMultiplier (u' v) (ψ' v)
  have hm₀ : m'=m₀ := funext hEq
  have hu' : Measurable u' := hu.add (Complex.measurable_re.comp (hr.comp hγ))
  have hψ' : Measurable ψ' := hψ.add (Complex.measurable_im.comp (hr.comp hγ))
  have hMI' : Integrable m₀ ω := hm₀ ▸ hMI
  have hDet' : (∫⁻ x : X×R×U,
      ‖ginibreCanonicalShiftedSchurIntegral a z W x.1 x.2.1
        (ginibreClosedHeightReadout ((fun _ : X×R ↦ U₀) (x.1,x.2.1)) (γ x.2.2))-c‖ₑ
        ∂μ.prod (ν.prod (ω.withDensity w)))≤D := hDet
  obtain ⟨hI,hAbs,hBound⟩ := integrable_and_enorm_ginibreCanonicalShiftedSchurIntegral_sub_le
    μ ν ω b u' ψ' hu' hψ' γ hγ (fun _ ↦ U₀) measurable_const a z W c hD hMI' hDet'
  have hProd (p : (X×R)×U) : m₀ p.2*K (p.1,γ p.2)=m p.2*f (p.1,γ p.2) := by
    change m₀ p.2*K (p.1,γ p.2)=m p.2*(Complex.exp (r (γ p.2))*K (p.1,γ p.2))
    rw [← hm₀,mul_assoc]
  have hI' : Integrable (fun y : (X×R)×U ↦ m y.2*f (y.1,γ y.2)) (μν.prod ω) :=
    hI.congr (ae_of_all _ hProd)
  let read (p : (X×R)×U) : X×R×U := (p.1.1,p.1.2,ginibreClosedHeightReadout U₀ p.2)
  have hRead : Measurable read := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
    ((measurable_ginibreClosedHeightReadout l).comp (measurable_const.prodMk measurable_snd)))
  have hK : Measurable K := (measurable_ginibreCanonicalShiftedSchurIntegral a z W).comp hRead
  have hF : Measurable f := (Complex.measurable_exp.comp (hr.comp measurable_snd)).mul hK
  obtain ⟨hInt,hTrans⟩ := H f hF hI'
  have hm : Measurable m :=
    (Complex.measurable_ofReal.comp (continuous_ginibreAngularHeatCutoff b).measurable).mul
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hu).add
        ((Complex.measurable_ofReal.comp hψ).const_mul Complex.I)))
  have hAbsChart := lintegral_enorm_ginibreSignedChart_product_le μν μH ω γ F₀ hF₀ m hm f hF
    (cH:ℂ) hγ H hI'
  have hNorm (y : (X×R)×U) : ‖m y.2*f (y.1,γ y.2)‖ₑ=‖m₀ y.2*K (y.1,γ y.2)‖ₑ :=
    congrArg (fun z : ℂ ↦ ‖z‖ₑ) (hProd y).symm
  have hAbs' : (∫⁻ y : (X×R)×U,‖m y.2*f (y.1,γ y.2)‖ₑ ∂μν.prod ω)≤
      D+μν univ*‖c‖ₑ*(∫⁻ y,‖m' y‖ₑ ∂ω) := by
    simp only [hNorm,hm₀]
    exact hAbs
  refine ⟨hInt,hAbsChart.trans (mul_le_mul' le_rfl hAbs'),?_⟩
  rw [hTrans,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hH.ne')]
  have hJ : (∫ y : (X×R)×U,m₀ y.2*K (y.1,γ y.2) ∂μν.prod ω)=
      ∫ y : (X×R)×U,m y.2*f (y.1,γ y.2) ∂μν.prod ω :=
    integral_congr_ae (ae_of_all _ hProd)
  rw [← hJ]
  exact (show ‖(∫ y : (X×R)×U,m₀ y.2*K (y.1,γ y.2) ∂μν.prod ω)-
      ((μν.real univ:ℝ):ℂ)*c‖ₑ≤D+μν univ*‖c‖ₑ*(∫⁻ y,‖m₀ y-1‖ₑ ∂ω) from hBound).trans
    (by rw [← hm₀])

end NHBandPoisson
