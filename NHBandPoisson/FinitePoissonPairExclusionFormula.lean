module

public import NHBandPoisson.FinitePoissonExclusionFormula
public import NHBandPoisson.PoissonIIDPairExclusionExpectation

/-! The expected number of eligible ordered pairs with no forbidden
competitor integrates their void probability against the intensity product. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson.FinitePlanarPoisson

def competitorFreePairCount (A : Set (ℂ × ℂ)) (G : Set ((ℂ × ℂ) × ℂ)) (p : State) : ℝ :=
  poissonIIDPairExclusionSum (A.indicator 1) (Gᶜ.indicator 1) p

theorem measurable_competitorFreePairCount {A : Set (ℂ × ℂ)} {G : Set ((ℂ × ℂ) × ℂ)}
    (hA : MeasurableSet A) (hG : MeasurableSet G) :
    Measurable (competitorFreePairCount A G) :=
  measurable_poissonIIDPairExclusionSum (measurable_const.indicator hA) (measurable_const.indicator hG.compl)

set_option maxHeartbeats 5800000 in
theorem integral_competitorFreePairCount (σ : Measure ℂ) [IsFiniteMeasure σ]
    (hσ : σ univ ≠ 0) {A : Set (ℂ × ℂ)} {G : Set ((ℂ × ℂ) × ℂ)} (hA : MeasurableSet A) (hG : MeasurableSet G) :
    (∫ p, competitorFreePairCount A G p ∂stateLaw σ) =
      ∫ z in A, Real.exp (-σ.real (Prod.mk z ⁻¹' G)) ∂σ.prod σ := by
  let ν := positions σ
  let r := (σ univ).toReal
  let f : ℂ × ℂ → ℝ := A.indicator 1
  let g : (ℂ × ℂ) × ℂ → ℝ := Gᶜ.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  have hg : Measurable g := measurable_const.indicator hG.compl
  have hf₁ z : f z ∈ Icc (0 : ℝ) 1 := by by_cases h : z ∈ A <;> simp [f, h]
  have hg₁ z : g z ∈ Icc (0 : ℝ) 1 := by by_cases h : z ∈ G <;> simp [g, h]
  have hr : (rate σ : ℝ) = r := rfl
  have hr₀ : r ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hσ, measure_ne_top σ _⟩
  have hν : ν = (σ univ)⁻¹ • σ := by rw [show ν = positions σ from rfl, positions, ite_eq_right hσ]
  let U (z : ℂ × ℂ) := Prod.mk z ⁻¹' G
  have hComp z : (∫ w, g (z, w) ∂ν) = 1 - ν.real (U z) := by
    have hEq (w : ℂ) : g (z, w) = ((U z)ᶜ).indicator (1 : ℂ → ℝ) w := by
      by_cases h : (z, w) ∈ G <;> simp [g, U, h]
    simp_rw [hEq]
    rw [integral_indicator_one (hG.preimage measurable_prodMk_left).compl,
      measureReal_compl (hG.preimage measurable_prodMk_left), probReal_univ]
  have hWeight (z : ℂ × ℂ) : r * ((∫ w, g (z, w) ∂ν) - 1) = -σ.real (U z) := by
    rw [hComp]
    have hU : ν.real (U z) = r⁻¹ * σ.real (U z) := by
      rw [hν, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rfl
    rw [hU]
    field_simp [hr₀]
    ring
  change (∫ p, poissonIIDPairExclusionSum f g p ∂poissonIIDLaw (rate σ) ν) = _
  rw [integral_poissonIIDPairExclusionSum _ ν hf hg hf₁ hg₁, hr]
  simp_rw [hWeight]
  have hFactor z : f z * (r^2 * Real.exp (-σ.real (U z))) = r^2 * (f z * Real.exp (-σ.real (U z))) := by ring
  simp_rw [hFactor]
  haveI : IsFiniteMeasure ((σ univ)⁻¹ • σ) :=
    σ.smul_finite (ENNReal.inv_ne_top.mpr hσ)
  have hProd : ν.prod ν = ((σ univ)⁻¹ * (σ univ)⁻¹) • σ.prod σ := by
    rw [hν, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [integral_const_mul, hProd, integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_inv, smul_eq_mul]
  change r^2 * ((r⁻¹ * r⁻¹) * (∫ z, f z * Real.exp (-σ.real (U z)) ∂σ.prod σ)) = _
  have hc : r^2 * (r⁻¹ * r⁻¹) = 1 := by field_simp [hr₀]
  rw [← mul_assoc, hc, one_mul]
  have hI (z : ℂ × ℂ) : f z * Real.exp (-σ.real (U z)) =
      A.indicator (fun w ↦ Real.exp (-σ.real (U w))) z := by
    by_cases hz : z ∈ A <;> simp [f, hz]
  simp_rw [hI]
  exact integral_indicator hA

end NHBandPoisson.FinitePlanarPoisson
