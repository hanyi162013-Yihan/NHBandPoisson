module

public import NHBandPoisson.CrossoverDefectWeightIntegral

/-! At each specified crossover defect, either the positive or the
angular coordinate supplies the exponential loss. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem setLIntegral_crossoverDefectPairWeight_le {a B δ : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hBa : B ≤ a) (hδ : 0 ≤ δ) :
    let w (x : ℝ) := ENNReal.ofReal (Real.exp (-3 * a * crossoverDefectPenalty x + B * |x|))
    let Z := ENNReal.ofReal (Real.exp B * (Real.sqrt (Real.pi / a) + 2 / a))
    (∫⁻ x : ℝ × ℝ in {x | δ ≤ |x.1| ∨ δ ≤ |x.2|}, w x.1 * w x.2) ≤
      2 * ENNReal.ofReal (Real.exp (-a * min (δ ^ 2) δ)) * Z ^ 2 := by
  intro w Z
  let S := {x : ℝ | δ ≤ |x|}
  let E := {x : ℝ × ℝ | δ ≤ |x.1| ∨ δ ≤ |x.2|}
  let L := ENNReal.ofReal (Real.exp (-a * min (δ ^ 2) δ))
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hE : MeasurableSet E := (hS.preimage measurable_fst).union (hS.preimage measurable_snd)
  have hm : Measurable w := by
    unfold w crossoverDefectPenalty
    fun_prop
  have hM : Measurable (S.indicator w) := hm.indicator hS
  have hAll : (∫⁻ x, w x) ≤ Z := by
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
      (lintegral_crossoverDefectWeight_le ha hB hBa)
    have hp : 0 ≤ crossoverDefectPenalty x := le_min (sq_nonneg _) (abs_nonneg _)
    have hCoeff : -3 * a ≤ -2 * a := by linarith only [ha]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hCoeff hp) _
  have hTail : (∫⁻ x, S.indicator w x) ≤ L * Z := by
    rw [lintegral_indicator hS]
    exact setLIntegral_crossoverDefectWeight_le ha hB hBa hδ
  have hPt (x : ℝ × ℝ) :
      E.indicator (fun y ↦ w y.1 * w y.2) x ≤
        S.indicator w x.1 * w x.2 + w x.1 * S.indicator w x.2 := by
    by_cases hx : x.1 ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ E from Or.inl hx)]
      exact le_self_add
    · by_cases hy : x.2 ∈ S
      · rw [indicator_of_mem hy, indicator_of_mem (show x ∈ E from Or.inr hy)]
        exact le_add_self
      · rw [indicator_of_notMem (show x ∉ E from fun h ↦ h.elim hx hy)]
        exact zero_le
  rw [← lintegral_indicator hE]
  refine (lintegral_mono hPt).trans ?_
  have hFirst : Measurable (fun x : ℝ × ℝ ↦ S.indicator w x.1 * w x.2) :=
    (hM.comp measurable_fst).mul (hm.comp measurable_snd)
  rw [lintegral_add_left hFirst]
  change (∫⁻ x, S.indicator w x.1 * w x.2 ∂(volume : Measure ℝ).prod volume) +
    (∫⁻ x, w x.1 * S.indicator w x.2 ∂(volume : Measure ℝ).prod volume) ≤ _
  rw [lintegral_prod_mul hM.aemeasurable hm.aemeasurable,
    lintegral_prod_mul hm.aemeasurable hM.aemeasurable]
  refine (add_le_add (mul_le_mul' hTail hAll) (mul_le_mul' hAll hTail)).trans_eq ?_
  change L * Z * Z + Z * (L * Z) = 2 * L * Z ^ 2
  simp only [pow_two, two_mul, add_mul]
  ac_rfl

end NHBandPoisson
