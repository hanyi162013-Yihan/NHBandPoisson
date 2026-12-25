module

public import PeriodicBands.SelectedProjectionImage
public import PeriodicBands.BoundedUncenteredProjection
public import PeriodicBands.BadEventIntegralBound

/-! # Projection concentration on the original product law via bounded components

The sampling law is transported exactly, and the conditional failure bound is
integrated over selectors and complementary samples. The bounded component
need not be centered, and the complementary law needs no moment assumption.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem projection_concentration_from_selected_components {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι]
    (μ ν ρ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (p : unitInterval) (hp : 0 < (p : ℝ))
    (hSample : ∀ i, MeasurePreserving directSelectedSample
      ((projectionSelectorAuxMeasure p (ρ i)).prod (ν i)) (μ i))
    {B v : ℝ} (hB : 0 ≤ B) (hv : 0 < v)
    (hBound : ∀ i, ∀ᵐ x ∂ν i, |x| ≤ B)
    (hVariance : ∀ i, v ≤ ProbabilityTheory.variance (fun x : ℝ => x) (ν i))
    (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (b : κ → ℂ) :
    (Measure.pi μ).real {x : ι → ℝ | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤
      (v * (p : ℝ) / 8) * (∑ i, ∑ j, ‖T i j‖ ^ 2)} ≤
      2 * Real.exp (-(realProjectionFailureRate (2 * B) v * (p : ℝ) / 2) * (∑ i, ∑ j, ‖T i j‖ ^ 2)) +
        Real.exp (-((p : ℝ) ^ 2 / 2) * (∑ i, ∑ j, ‖T i j‖ ^ 2)) := by
  let S := ∑ i, ∑ j, ‖T i j‖ ^ 2
  let μA := Measure.pi (fun i => projectionSelectorAuxMeasure p (ρ i))
  let μV := Measure.pi ν
  have hMP := projectionPatternSample_measurePreserving μ ν ρ p hSample
  let E0 : Set (ι → ℝ) := {x | (∑ i, ‖(T *ᵥ (fun j => (x j : ℂ))) i + b i‖ ^ 2) ≤ (v * (p : ℝ) / 8) * S}
  have hE0 : MeasurableSet E0 := by
    dsimp only [E0]
    apply measurableSet_le
    · simp only [Matrix.mulVec, dotProduct]
      fun_prop
    · fun_prop
  let E := projectionPatternSample ⁻¹' E0
  have hE : MeasurableSet E := hMP.measurable hE0
  let q : (ι → ProjectionSelectorAux) → ℝ := fun x => μV.real {y | (x, y) ∈ E}
  have hq : Integrable q μA := section_probability_integrable μA μV hE
  let Bad0 : Set (ι → Bool) := {σ | (∑ i, ∑ j, ‖complexSelectedColumns T σ i j‖ ^ 2) ≤ (p : ℝ) * S / 2}
  have hBad0 : MeasurableSet Bad0 := (Set.toFinite _).measurableSet
  let Bad := (fun x : ι → ProjectionSelectorAux => fun i => (x i).1) ⁻¹' Bad0
  have hSel := projectionPattern_selector_measurePreserving p ρ
  have hBad : MeasurableSet Bad := hSel.measurable hBad0
  let C := 2 * Real.exp (-(realProjectionFailureRate (2 * B) v * (p : ℝ) / 2) * S)
  have hGood : ∀ᵐ x ∂μA, x ∉ Bad → q x ≤ C := by
    apply ae_of_all
    intro x hx
    let σ : ι → Bool := fun j => (x j).1
    let T' := complexSelectedColumns T σ
    let S' := ∑ i, ∑ j, ‖T' i j‖ ^ 2
    let b' : κ → ℂ := fun i => b i + (T *ᵥ (fun j => (projectionUnselectedVector x j : ℂ))) i
    have hRet : (p : ℝ) * S / 2 ≤ S' := le_of_not_ge hx
    have hSmall := bounded_uncentered_complex_projection_smallBall ν hB hBound hv hVariance T'
      (complexSelectedColumns_norm_le_one T hT σ) b'
    have hSub : {y : ι → ℝ | (x, y) ∈ E} ⊆
        {y : ι → ℝ | (∑ i, ‖(T' *ᵥ (fun j => (y j : ℂ))) i + b' i‖ ^ 2) ≤ (v / 4) * S'} := by
      intro y hy
      change (∑ i, ‖(T *ᵥ (fun j => (projectionPatternSample (x, y) j : ℂ))) i + b i‖ ^ 2) ≤ _ at hy
      change (∑ i, ‖(T' *ᵥ (fun j => (y j : ℂ))) i + b' i‖ ^ 2) ≤ _
      simp only [projectionPattern_affine_image] at hy
      have hScale := mul_le_mul_of_nonneg_left hRet (show 0 ≤ v / 4 by positivity)
      linarith
    have hQ : q x ≤ 2 * Real.exp (-realProjectionFailureRate (2 * B) v * S') :=
      (measureReal_mono (μ := μV) (h₂ := measure_ne_top _ _) hSub).trans hSmall
    apply hQ.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hRate := (realProjectionFailureRate_pos (2 * B) hv).le
    have hScale := mul_le_mul_of_nonneg_left hRet hRate
    nlinarith
  have hAverage := integral_le_constant_add_bad_probability μA q hq Bad hBad
    (by dsimp only [C]; positivity) (ae_of_all _ (fun _ => measureReal_le_one)) hGood
  have hBadEq := congrArg ENNReal.toReal (hSel.measure_preimage hBad0.nullMeasurableSet)
  change μA.real Bad = (EllipticLaw.subsetSamplingMeasure p).real Bad0 at hBadEq
  have hBadBound : μA.real Bad ≤ Real.exp (-((p : ℝ) ^ 2 / 2) * S) := by
    rw [hBadEq]
    exact original_selector_retains_complex_column_energy T hT p
  have hOrig := congrArg ENNReal.toReal (hMP.measure_preimage hE0.nullMeasurableSet)
  change (μA.prod μV).real E = (Measure.pi μ).real E0 at hOrig
  rw [← hOrig, product_event_real_eq_integral_sections μA μV hE]
  change (∫ x, q x ∂μA) ≤ _
  exact hAverage.trans (add_le_add le_rfl hBadBound)

end PeriodicBands
