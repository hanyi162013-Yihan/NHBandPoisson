module

public import NHBandPoisson.FinitePoissonExclusionFormula
public import NHBandPoisson.PoissonIIDTupleExclusionExpectation

/-! The expected number of eligible ordered tuples with no forbidden
competitor integrates their void probability against the finite intensity product. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson.FinitePlanarPoisson

variable {I : Type*} [Fintype I]

def competitorFreeTupleCount (A : Set (I → ℂ)) (G : Set ((I → ℂ) × ℂ)) (p : State) : ℝ :=
  poissonIIDTupleExclusionSum (A.indicator 1) (Gᶜ.indicator 1) p

theorem measurable_competitorFreeTupleCount {A : Set (I → ℂ)} {G : Set ((I → ℂ) × ℂ)}
    (hA : MeasurableSet A) (hG : MeasurableSet G) :
    Measurable (competitorFreeTupleCount A G) :=
  measurable_poissonIIDTupleExclusionSum (measurable_const.indicator hA) (measurable_const.indicator hG.compl)

set_option maxHeartbeats 5800000 in
theorem integral_competitorFreeTupleCount (σ : Measure ℂ) [IsFiniteMeasure σ]
    (hσ : σ univ ≠ 0) {A : Set (I → ℂ)} {G : Set ((I → ℂ) × ℂ)} (hA : MeasurableSet A) (hG : MeasurableSet G) :
    (∫ p, competitorFreeTupleCount A G p ∂stateLaw σ) =
      ∫ z in A, Real.exp (-σ.real (Prod.mk z ⁻¹' G)) ∂Measure.pi (fun _ : I ↦ σ) := by
  let ν := positions σ
  let r := (σ univ).toReal
  let k := Fintype.card I
  let f : (I → ℂ) → ℝ := A.indicator 1
  let g : ((I → ℂ) × ℂ) → ℝ := Gᶜ.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  have hg : Measurable g := measurable_const.indicator hG.compl
  have hf₁ z : f z ∈ Icc (0 : ℝ) 1 := by by_cases h : z ∈ A <;> simp [f, h]
  have hg₁ z : g z ∈ Icc (0 : ℝ) 1 := by by_cases h : z ∈ G <;> simp [g, h]
  have hr : (rate σ : ℝ) = r := rfl
  have hr₀ : r ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hσ, measure_ne_top σ _⟩
  have hν : ν = (σ univ)⁻¹ • σ := by rw [show ν = positions σ from rfl, positions, ite_eq_right hσ]
  let U (z : I → ℂ) := Prod.mk z ⁻¹' G
  have hComp z : (∫ w, g (z, w) ∂ν) = 1 - ν.real (U z) := by
    have hEq (w : ℂ) : g (z, w) = ((U z)ᶜ).indicator (1 : ℂ → ℝ) w := by
      by_cases h : (z, w) ∈ G <;> simp [g, U, h]
    simp_rw [hEq]
    rw [integral_indicator_one (hG.preimage measurable_prodMk_left).compl,
      measureReal_compl (hG.preimage measurable_prodMk_left), probReal_univ]
  have hWeight (z : I → ℂ) : r * ((∫ w, g (z, w) ∂ν) - 1) = -σ.real (U z) := by
    rw [hComp]
    have hU : ν.real (U z) = r⁻¹ * σ.real (U z) := by
      rw [hν, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rfl
    rw [hU]
    field_simp [hr₀]
    ring
  change (∫ p, poissonIIDTupleExclusionSum f g p ∂poissonIIDLaw (rate σ) ν) = _
  rw [integral_poissonIIDTupleExclusionSum _ ν hf hg hf₁ hg₁, hr]
  simp_rw [hWeight]
  have hFactor z : f z * (r^k * Real.exp (-σ.real (U z))) = r^k * (f z * Real.exp (-σ.real (U z))) := by ring
  change (∫ z, f z * (r^k * Real.exp (-σ.real (U z))) ∂Measure.pi (fun _ : I ↦ ν)) = _
  simp_rw [hFactor]
  haveI : IsFiniteMeasure ((σ univ)⁻¹ • σ) :=
    σ.smul_finite (ENNReal.inv_ne_top.mpr hσ)
  have hProd : Measure.pi (fun _ : I ↦ ν) =
      ((σ univ)⁻¹)^k • Measure.pi (fun _ : I ↦ σ) := by
    rw [hν]
    apply Measure.pi_eq
    intro S _
    rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
    simp_rw [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rfl
  rw [integral_const_mul, hProd, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv, smul_eq_mul]
  change r^k * (r⁻¹^k * (∫ z, f z * Real.exp (-σ.real (U z)) ∂Measure.pi (fun _ : I ↦ σ))) = _
  have hC : r^k * r⁻¹^k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr₀, one_pow]
  rw [← mul_assoc, hC, one_mul]
  have hI (z : I → ℂ) : f z * Real.exp (-σ.real (U z)) =
      A.indicator (fun w ↦ Real.exp (-σ.real (U w))) z := by
    by_cases hz : z ∈ A <;> simp [f, hz]
  simp_rw [hI]
  exact integral_indicator hA

end NHBandPoisson.FinitePlanarPoisson
