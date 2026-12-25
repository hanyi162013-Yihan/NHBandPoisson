module

public import NHBandPoisson.CrossoverCompactChartLikelihoodReadout
public import NHBandPoisson.GinibreSpectralBridgeIntegralWeight
public import NHBandPoisson.CrossoverCompactPressureTransfer

/-! Exact normalization of a closed angular chart integral against the
compact heat bridge. The change of variables and the heat density
factorization apply at every positive total time. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "H" => complexUnitaryHaar (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin (l+1)×(Fin k×Fin k)→ℝ)
local notation "Ω" => (Fin (l+1)→G)

theorem ginibreComplexAngularMultiplier_eq_crossoverPhase (r s : ℝ) :
    ginibreComplexAngularMultiplier r s=(Real.exp r:ℂ)*compactPhaseCharacter 1 s := by
  unfold ginibreComplexAngularMultiplier compactPhaseCharacter
  rw [Complex.exp_add,← Complex.ofReal_exp]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 8000000 in
theorem integral_ginibreClosedAngularChart_eq_crossoverCompactBridge
    {t q : ℝ} (ht : 0<t) (hq : 0≤q) (hq₁ : q<1) (W : ℝ)
    (ζ : G→M) (X : Ω→V) (cut : Ω→ℝ) (mark F : Ω→ℂ)
    (hζ : Measurable ζ) (hX : Measurable X) (hcut : Measurable cut) (hmark : Measurable mark)
    (hCoord : ∀ u,ginibreCyclicCoordinateTransfer (finRotate (l+1)).symm
      (ginibreAngularIncrementWeight q) (1-ginibreAngularIncrementWeight q) (X u)=
        ginibreCyclicCoordinateEncode (ζ ∘ u))
    (hPos : ∀ u,cut u≠0 → 0<crossoverCompactCyclicHaarJacobian q (X u) ∧
      ∀ i,0<ginibreUnitaryHeatReal k t (u i)) :
    let μ := Measure.pi (fun _ : Fin l ↦ H)
    let B := @ginibreClosedIncrements G _ l
    let ν := ginibreSpectralHeatBridge k t l
    let S (u : Ω) := ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W q
      (ginibreCyclicCoordinateMatrix (X u))
    let J (u : Ω) := crossoverCompactCyclicHaarJacobian q (X u)
    let Z (u : Ω) := crossoverCompactChartLogAmplitude t W q (X u) (ζ ∘ u) u
    let d := crossoverCompactCyclicLinearJacobian k l q
    let C := d*(ginibreHeatGaussianPrefactor k t)^(l+1)
    (∫ x,F (B x) ∂μ)=
        (∫ x,(cut (B x):ℂ)*(Complex.exp (S (B x))/(J (B x):ℂ))*mark (B x) ∂μ) →
    (∫ x,F (B x) ∂μ)=
      ((ginibreUnitarySpectralHeatPeak k ((l+1:ℝ)*t)/C:ℝ):ℂ)*
        (∫ u,(cut u:ℂ)*((Real.exp (Z u):ℂ)*compactPhaseCharacter 1 (S u).im)*mark u ∂ν) := by
  intro μ B ν S J Z d C hTransport
  have hZ : Measurable Z := measurable_crossoverCompactChartLogAmplitude_comp t W q X (fun u ↦ ζ ∘ u) id hX
    (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)) measurable_id hCoord
  have hS : Measurable S := measurable_crossoverCompactChartAction_comp W q X hX
  let w (u : Ω) := (cut u:ℂ)*((Real.exp (Z u):ℂ)*compactPhaseCharacter 1 (S u).im)*mark u
  have hw : Measurable w := ((Complex.continuous_ofReal.measurable.comp hcut).mul
    ((Complex.continuous_ofReal.measurable.comp hZ.exp).mul
      ((measurable_compactPhaseCharacter 1).comp (Complex.continuous_im.measurable.comp hS)))).mul hmark
  let Q (u : Ω) := ∏ i,ginibreUnitaryHeatReal k t (u i)
  have hPoint (u : Ω) : (cut u:ℂ)*(Complex.exp (S u)/(J u:ℂ))*mark u=((Q u/C:ℝ):ℂ)*w u := by
    by_cases hu : cut u=0
    · simp only [w,hu,Complex.ofReal_zero,zero_mul,mul_zero]
    · obtain ⟨hJ,hHeat⟩ := hPos u hu
      have hd : 0<d := crossoverCompactCyclicLinearJacobian_pos hq hq₁
      have h := exp_div_ginibreAngularHeatJacobian_eq ht hd hJ (S u) (ζ ∘ u) u hHeat
      change Complex.exp (S u)/(J u:ℂ)=((Q u/(d*(ginibreHeatGaussianPrefactor k t)^(Fintype.card (Fin (l+1)))):ℝ):ℂ)*
        ginibreComplexAngularMultiplier (ginibreAngularHeatRealError t d (J u) (S u) (ζ ∘ u) u) (S u).im at h
      rw [Fintype.card_fin,← crossoverCompactChartLogAmplitude_eq_heatRealError,
        ginibreComplexAngularMultiplier_eq_crossoverPhase] at h
      rw [h]
      dsimp only [C,w,Z]
      ring
  rw [hTransport]
  calc
    _ = (C⁻¹:ℝ)*(∫ x,(Q (B x):ℂ)*w (B x) ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        change (cut (B x):ℂ)*(Complex.exp (S (B x))/(J (B x):ℂ))*mark (B x)=
          (C⁻¹:ℝ)*((Q (B x):ℂ)*w (B x))
        rw [hPoint,div_eq_mul_inv,Complex.ofReal_mul]
        ring
    _ = _ := by
      rw [← integral_ginibreSpectralHeatBridge_eq_weighted k l ht w hw]
      change (C⁻¹:ℝ)*((ginibreUnitarySpectralHeatPeak k ((l+1:ℝ)*t):ℂ)*(∫ u,w u ∂ν))=
        ((ginibreUnitarySpectralHeatPeak k ((l+1:ℝ)*t)/C:ℝ):ℂ)*(∫ u,w u ∂ν)
      rw [← mul_assoc,← Complex.ofReal_mul,div_eq_mul_inv,mul_comm C⁻¹]

end NHBandPoisson
